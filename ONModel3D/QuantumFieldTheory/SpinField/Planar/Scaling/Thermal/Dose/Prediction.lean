module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

/-! From single-box predictions at orders at most twelve to the
homogeneously heated law. The wall costs, the ratio of units and all
constants for microscopic terms are taken from the critical lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Cumulant
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {s : Set ℝ} {M R K k l : ℕ} {C a H q Δ : ℝ}
  {T : ℕ → ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

theorem Local.mono (h : Local ν T M R K k a H) (hk : k ≤ l) :
    Local ν T M R K l a H := by
  intro n x flag j A hA z hz m hm hd
  exact h x flag j A hA z hz m (hk.trans hm) fun i hi j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Forest.gap_pos _ _).le).trans
      (hd i hi j hj)

/-- Only the two finite-order parts of the local induction are left.
There is no growth condition on the order of a global expansion. -/
def Twelve (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M : ℕ) : Prop :=
  (∃ A ≥ (0 : ℝ), ∀ᶠ R in atTop, Low ν T M R 12 (11/4) A) ∧
    (∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop, Local ν T M R 12 k (11/4) H)

theorem forest (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (h : Twelve ν (Unit.T ν) M) : Forest ν (Unit.T ν) M := by
  obtain ⟨⟨A,hA,hl⟩,l,hl',H,hH,hp'⟩ := h
  obtain ⟨U,hU,hu⟩ := single_unit hν hS hp hs he
  obtain ⟨m,hm⟩ := eventually_atTop.mp hc
  let k := max m l
  have hk : 0 < k := hl'.trans_le (le_max_right ..)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hb : 1 ≤ 64 * (k : ℝ) := by linarith only [hk']
  refine twelve hb hA hl fun η hη => ⟨2 * cost k η (11/4) C H U,
    mul_pos zero_lt_two (cost_pos ..),?_⟩
  filter_upwards [hp',eventually_gt_atTop 0] with R hL hR
  exact split hν hC (fun _ h => hm _ ((le_max_left ..).trans h)) hR (by norm_num) hH
    (zero_le_one.trans hU) (hL.mono (le_max_right ..)) (hu M R 12 hR)
    hk hb le_rfl hη

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hf : ∀ᶠ M in atTop, Twelve ν (Unit.T ν) M)
    (hq : 0 ≤ q) (h : HeatedLimit ν S p (Unit.T ν) q u Q P)
    (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S p (Unit.T ν) q (u i) (h.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ B : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < B :=
  Dose.actual hν hS hp hs he hC hc
    (hf.mono fun _ h => forest hν hS hp hs he hC hc h) hq h hd hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
