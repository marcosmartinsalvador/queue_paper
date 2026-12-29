import conjectures.queue_paper.Layout

/-! Section 2, first part: monotone colourings (Lemmas 2.1 and 2.2). -/

namespace QueuePaper

open SimpleGraph

variable {X Y κ : Type} {E : X → Y → Prop}

/-- **Lemma 2.1.** A `q`-queue layout of a bipartite graph gives orders of the two sides and a
monotone colouring with at most `2q` colours: the queue of the edge `(x, y)`, and whether `x`
comes before `y`. Queue `i` and the direction are written as the number `2i` or `2i + 1`. -/
theorem lemma_2_1 {q : ℕ} (h : HasQueueLayout (bipartiteGraph E) q) :
    ∃ (_ : LinearOrder X) (_ : LinearOrder Y) (φ : X → Y → ℕ),
      IsMonotone E φ ∧ ∀ x y, E x y → φ x y < 2 * q := by
  classical
  obtain ⟨o, col, hcol⟩ := h
  let c {x : X} {y : Y} (h : E x y) : Fin q := col ⟨s(.inl x, .inr y), h⟩
  refine ⟨LinearOrder.lift' (fun x : X => (Sum.inl x : X ⊕ Y)) Sum.inl_injective,
    LinearOrder.lift' (fun y : Y => (Sum.inr y : X ⊕ Y)) Sum.inr_injective,
    fun x y => if h : E x y then
      2 * (c h : ℕ) + if (Sum.inl x : X ⊕ Y) < .inr y then 1 else 0 else 0, ?_, ?_⟩
  swap
  · intro x y h
    have := (c h).2
    simp only [h, dite_true]
    split_ifs <;> omega
  intro x y x' y' h1 h2 hc hy
  change (Sum.inr y : X ⊕ Y) < .inr y' at hy
  change (Sum.inl x : X ⊕ Y) ≤ .inl x'
  by_contra hx
  rw [not_le] at hx
  simp only [h1, h2, dite_true] at hc
  have hc1 : c h2 = c h1 := by
    apply Fin.ext
    split_ifs at hc <;> omega
  have hc2 : (Sum.inl x : X ⊕ Y) < .inr y ↔ (Sum.inl x' : X ⊕ Y) < .inr y' := by
    split_ifs at hc with h3 h4 h4
    · exact iff_of_true h3 h4
    · omega
    · omega
    · exact iff_of_false h3 h4
  have e1 : s((Sum.inl x : X ⊕ Y), .inr y) ∈ edgeClass (bipartiteGraph E) col (c h1) := ⟨h1, rfl⟩
  have e2 : s((Sum.inl x' : X ⊕ Y), .inr y') ∈ edgeClass (bipartiteGraph E) col (c h1) :=
    ⟨h2, hc1⟩
  by_cases hxy : (Sum.inl x : X ⊕ Y) < .inr y
  · -- `x' < x < y < y'`
    exact hcol _ _ _ _ _ e2 e1 ⟨hx, hxy, hy⟩
  · -- `y < y' < x' < x`
    have hxy' : (Sum.inr y' : X ⊕ Y) < .inl x' :=
      lt_of_le_of_ne (not_lt.mp (fun h => hxy (hc2.mpr h))) (by simp)
    exact hcol _ (.inr y) (.inl x) (.inr y') (.inl x') (mem_swap e1) (mem_swap e2)
      ⟨hy, hxy', hx⟩

variable [LinearOrder X] [LinearOrder Y] {φ : X → Y → κ}

/-- **Lemma 2.2(a).** -/
theorem lemma_2_2a (mono : IsMonotone E φ) {z z' : X} (hz : z < z') {y y' : Y} {c : κ}
    (h : E z y) (hc : φ z y = c) (h' : E z' y') (hc' : φ z' y' = c) : y ≤ y' := by
  by_contra hy
  exact absurd (mono z' y' z y h' h (hc'.trans hc.symm) (not_le.mp hy)) (not_le.mpr hz)

/-- **Lemma 2.2(b).** -/
theorem lemma_2_2b (mono : IsMonotone E φ) {x x' : X} {y₁ y y₂ : Y} {d : κ}
    (h₁ : E x y₁) (c₁ : φ x y₁ = d) (h₂ : E x y₂) (c₂ : φ x y₂ = d)
    (h : E x' y) (c : φ x' y = d) (lt₁ : y₁ < y) (lt₂ : y < y₂) : x' = x :=
  le_antisymm (mono x' y x y₂ h h₂ (c.trans c₂.symm) lt₂)
    (mono x y₁ x' y h₁ h (c₁.trans c.symm) lt₁)

end QueuePaper
