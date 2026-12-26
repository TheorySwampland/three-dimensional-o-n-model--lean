module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Comparison

/-! The low-frequency input `center/sensitive.md` (4) for a strong plane in
the lattice with pendants. Positions may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang PhaseDiagram Moderate Moderate.Compare

variable {N : ℕ+} {β s h : ℝ} {a b : Fin N}

theorem abs_covariance_second_le (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (k : ℕ) (i j : DyadicTorus k) :
    let H := dyadicAction β a b k s h
    let M := mean H fun σ => (σ (.inl 0)).val a
    let K := mean H fun σ => (σ (.inl i)).val b * (σ (.inl j)).val b
    |covariance H (fun σ => Five.Harmonic.second a b (σ (.inl i)))
      (fun σ => Five.Harmonic.second a b (σ (.inl j)))| ≤ 176*(M^2*K+K^2) := by
  intro H M K
  have ht (x : DyadicTorus k) : mean H (fun σ => (σ (.inl x)).val a) = M :=
    mean_lattice_site β (dyadicProjection k) s h a b x (fun u => u.val a)
  have hb (x : DyadicTorus k) :
      mean H (fun σ => Five.Harmonic.second a b (σ (.inl x))) ∈ Set.Icc 0 (M^2) := by
    refine ⟨?_,(pendant_split_le hab hβ hs hh.le (dyadicProjection k) (.inl x)).trans_eq
      (congrArg (· ^ 2) (ht x))⟩
    simpa only [H, dyadicAction, Five.Harmonic.second, sq] using
      pendant_split_nonneg hab hβ hs hh.le (dyadicProjection k) (.inl x) (.inl x)
  have hu (x : DyadicTorus k) (y : Vertex (DyadicTorus k)) :
      0 ≤ (Pi.single (.inl x) (1:ℝ) : Vertex (DyadicTorus k) → ℝ) y := by
    rw [Pi.single_apply]
    split <;> positivity
  have hc := dyadic_covariance_le hab hβ hs hh.le k hab (hu i) (hu j)
  simp only [funext (Compare.projection_single (.inl i) a), funext (Compare.projection_single (.inl j) a),
    Compare.projection_single] at hc
  exact comparison (admits_pendant hab hβ hs hh.le (dyadicProjection k)) hab
    (magnetization_pos hab hβ hs hs' hh hh' k 0) (ht i) (ht j) (hb i) (hb j) hc

theorem covariance_second_le (_hN : 8 ≤ N.val) (hβ : 0 < β) (hab : a ≠ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 →
      ∀ i j : DyadicTorus k,
      let H := dyadicAction β a b k s h
      let M := mean H fun σ => (σ (.inl 0)).val a
      let K := mean H fun σ => (σ (.inl i)).val b * (σ (.inl j)).val b
      covariance H (fun σ => Five.Harmonic.second a b (σ (.inl i)))
        (fun σ => Five.Harmonic.second a b (σ (.inl j))) ≤ C*(M^2*K+K^2) :=
  ⟨176, by norm_num, fun k _ _ hs hs' hh hh' i j => (le_abs_self _).trans
    (abs_covariance_second_le hab hβ.le hs hs' hh hh' k i j)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
