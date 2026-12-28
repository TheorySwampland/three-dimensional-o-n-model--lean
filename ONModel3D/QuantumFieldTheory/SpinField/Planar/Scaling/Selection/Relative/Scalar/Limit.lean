module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Row

/-! Match every coefficient equation simultaneously, even when
infinitely many scalar observables are used. The entries occurring
in the marker generator have specified limits. The other entries
are constrained only by linear residuals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar

open Module Filter Measured Terminal
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Topology

variable {ι α : Type} {F : ι → MvPowerSeries ι ℝ} {M : ℕ}

structure View (F : ι → MvPowerSeries ι ℝ) (M : ℕ) where
  n : ℕ
  bound : n ≤ M
  ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n

def View.x (v : View F M) : Column ι v.n :=
  fun i => (v.ψ (read F M (MvPowerSeries.X i))).val

abbrev Row (F : ι → MvPowerSeries ι ℝ) (M : ℕ) :=
  ∀ v : View F M, ι → ι → Jet ℂ v.n

variable [Fintype ι] {T : Observation ι α} {D : Row F M}

def Matches (T : Observation ι α) (D : Row F M) : Prop :=
  let R := QuotientRing ι F M
  ∃ w : ℕ → α → R × R, ∀ v : View F M, ∀ z : α, ∀ L : Dual ℝ (Output ι v.n),
    Tendsto (fun s => L (check v.ψ T v.x z (w s))) atTop (𝓝 (L (T.seed z,0,D v)))

theorem Matches.solve (h : Matches T D) :
    ∃ q : α → QuotientRing ι F M × QuotientRing ι F M, ∀ v : View F M,
      Equation T v.x (readPair v.ψ ∘ q) ∧
      generator T (readPair v.ψ ∘ q) = columns (fun j i => D v i j) := by
  obtain ⟨w,hw⟩ := h
  let R := QuotientRing ι F M
  let := finite_ring F M
  let J := Σ v : View F M, α × Dual ℝ (Output ι v.n)
  let P := fun j : J => j.2.2.comp (check j.1.ψ T j.1.x j.2.1)
  let b := fun j : J => j.2.2 (T.seed j.2.1,0,D j.1)
  have hs (j : J) : ∃ S : Finset α, ∀ t : α → R × R, (∀ i ∈ S, t i = 0) → P j t = 0 := by
    obtain ⟨S,hS⟩ := support j.1.ψ T j.1.x j.2.1
    exact ⟨S,fun t ht => (congrArg j.2.2 (hS _ ht)).trans (map_zero _)⟩
  obtain ⟨q,hq⟩ := recover P b hs w (fun j => hw _ _ _)
  have he (v : View F M) (z : α) : check v.ψ T v.x z q = (T.seed z,0,D v) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro L
    rw [map_sub]
    exact sub_eq_zero.mpr (hq ⟨v,z,L⟩)
  refine ⟨q,fun v => ⟨fun z => ?_,?_⟩⟩
  · have heq := he v z
    rw [check_apply] at heq
    exact ⟨congrArg Prod.fst heq,sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) heq)⟩
  apply congrArg columns
  funext j i
  have heq := he v (T.row i)
  rw [check_apply] at heq
  exact congrFun (congrFun (congrArg (Prod.snd ∘ Prod.snd) heq) i) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar
end
