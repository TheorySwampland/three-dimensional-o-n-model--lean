module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Label
public import Mathlib.Topology.Ultrafilter

/-! Take the ultralimit after the angular test is fixed at each
lattice spacing. Two distinguished points have fixed prediction
budgets. Each stress pays for its final nearest-neighbor distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Delete.Exterior.Packing (History price)
open Delete.Exterior.Packing renaming density → cost, sites → insertionSites
open Delete.Exterior.Motion (Prices prediction_nonneg)
open scoped Topology

variable {E J : Type*} [NormedAddCommGroup E] {s : Slots E J}
    {M D C v : ℝ} {H : Stress.Fixed.Observable}

/-- The test only needs to avoid the strict interiors used for
projection. All centers, radii and the test are actual lattice data. -/
def Sample (H : Stress.Fixed.Observable) (s : Slots E J) (M D v : ℝ) : Prop :=
  let m := (insertionSites s).card
  ∃ (x : Fin (m+2) → Site) (q : Fin (m+2) → ℕ) (X : Fin (m+2) → Stress.Fixed.Observable),
    (∀ i, 2 ≤ q i) ∧ ApartAt x q ∧ (∀ i, IsBoundedObservable (X i)) ∧
    (∀ i, DependsOn (X i) (box (q i) : Set Site)) ∧ Exterior H x q ∧
    prediction (X 0) (q 0) ≤ D ∧ prediction (X (Fin.succ 0)) (q (Fin.succ 0)) ≤ D ∧
    Prices (insertionSites s) M (fun i : Fin m => prediction (X i.succ.succ) (q i.succ.succ)) ∧
    v = ∫ σ, boxWord x X σ * H σ ∂vacuum

theorem Sample.estimate (h : Sample H s M D v) (hH : TestBound H 1)
    (hb : ExteriorBound (freeState betaChi) C) (hc : 0 < C) (hd : 0 ≤ D) :
    |v| ≤ cost (C*M) s * (C*D)^2 := by
  obtain ⟨x,q,X,hq,hx,hf,hs,he,h₁,h₂,hp,rfl⟩ := h
  refine (hb hq hx hf hs hH he).trans ?_
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  have hn (i) := prediction_nonneg (hf i) (q i)
  have hm := hp.product (fun i => hn i.succ.succ)
  have hv := Finset.prod_nonneg (s := Finset.univ)
    (fun (i : Fin (insertionSites s).card) _ => hn i.succ.succ)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁
    (mul_le_mul h₂ hm hv hd) (mul_nonneg (hn _) hv) hd) (pow_nonneg hc.le _)).trans_eq ?_
  rw [cost,pow_add,mul_pow]
  ring

variable {ι : Type*} {U : Ultrafilter ι} {f : ι → ℝ} {W : ι → Stress.Fixed.Observable}

theorem sample_limit (h : ∀ᶠ i in (U : Filter ι), Sample (W i) s M D (f i))
    (hW : ∀ i, TestBound (W i) 1)
    (hb : ExteriorBound (freeState betaChi) C) (hc : 0 < C) (hd : 0 ≤ D) :
    Tendsto f (U : Filter ι) (𝓝 (limUnder (U : Filter ι) f)) ∧
      ‖limUnder (U : Filter ι) f‖ ≤ cost (C*M) s * (C*D)^2 := by
  let R := cost (C*M) s * (C*D)^2
  have hm : Set.Icc (-R) R ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    exact h.mono fun i hi => abs_le.mp (hi.estimate (hW i) hb hc hd)
  obtain ⟨x,hx,hf⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht : Tendsto f (U : Filter ι) (𝓝 x) := hf
  rw [ht.limUnder_eq,Real.norm_eq_abs]
  exact ⟨ht,abs_le.mpr hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
