module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wired
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Shell

/-! Testing the transfer on a unit scalar and one central spin
recovers the matching lower bound for the wired harmonic. Identifying
unused vertices in both directions relates it to the finite band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Length
open Thermal.Dose.Transport (magnet magnet_pos)

open Stress.Fixed (IsScalarProbe)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K M : ℝ} {L : ℕ}

theorem harmonic_lower (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hw : Wire.Input) :
    ∃ c > (0:ℝ), ∀ l m : ℕ, 1 ≤ l → l < m →
      c * (magnet ν m / magnet ν l) ≤ score l m (4*m) := by
  obtain ⟨C,hC,hp⟩ := Prediction.pin ht
  obtain ⟨a,ha,hu⟩ := spin_prediction_lower hν hw hC hp
  obtain ⟨B,hB,hv⟩ := spin_prediction_upper hν hC hp
  refine ⟨a/(2*C*B),by positivity,fun l m hl hm => ?_⟩
  have hs : IsScalarProbe (fun _ => 1) :=
    ⟨.of_continuous continuous_const,⟨0,fun _ _ _ => rfl⟩,fun _ _ _ _ => rfl⟩
  have h := wired_bound hC (hp l hl) hs (fun _ _ _ => rfl)
    (mem_box_norm.mpr (by simp) : (0 : Site) ∈ box (l/2)) hl hm 0
  have he : leg (fun _ => 1) 0 0 = fun σ => (σ 0).val 0 := funext fun σ => one_mul _
  rw [he] at h
  have h₁ := (hu m (hl.trans hm.le) 0).trans (h.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv l hl 0)
      (by positivity)) (score_nonneg ..)))
  have hl' := magnet_pos hν hl
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact h₁.trans_eq (by ring)

theorem harmonic_comparison (h : Length.Remote.Peaks K M L)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ l m N : ℕ, 1 ≤ l → l < m → 4*m ≤ N →
      c * (magnet ν m / magnet ν l) ≤ score l m N ∧
      score l m N ≤ C * (magnet ν m / magnet ν l) := by
  obtain ⟨hw⟩ := (h.ends hL).input hK hM ht
  obtain ⟨c,hc,ha⟩ := harmonic_lower hν ht hw
  obtain ⟨C,hC,hb⟩ := uniform_harmonic hν ht hK hM hL
    (h ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)
  exact ⟨c,hc,C,hC,fun l m N hl hm hN =>
    ⟨(ha l m hl hm).trans (score_mono l m hN),hb l m N hl hm.le⟩⟩

open XY.Current (internalBonds)

/-- The same upper estimate survives arbitrary deletions or weakening
of internal bonds, in every enclosing volume. -/
theorem weakened (h : Length.Remote.Peaks K M L)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ l m N : ℕ, 1 ≤ l → l < m →
      ∀ J : ↥(internalBonds (box N)) → ℝ, (∀ e, 0 ≤ J e) → (∀ e, J e ≤ betaChi) →
      ∀ j : ℕ, XY.fourier (Ring.identify (freeGraph betaChi_pos.le (box N))
        (wiring l m N)).charge J ((XY.evaluation none / XY.evaluation (some none)) ^ j) ≤
          (C * (magnet ν m / magnet ν l)) ^ j := by
  obtain ⟨C,hC,hb⟩ := uniform_harmonic hν ht hK hM hL
    (h ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)
  refine ⟨C,hC,fun l m N hl hm J hJ hJ' j => ?_⟩
  let g := Ring.identify (freeGraph betaChi_pos.le (box N)) (wiring l m N)
  refine le_trans ?_ ((Ring.harmonic_le_pow g none (some none) j).trans
    (pow_le_pow_left₀ (score_nonneg l m N) (hb l m N hl hm.le) j))
  rw [XY.fourier_eq,XY.fourier_eq]
  exact XY.comparison g.charge hJ hJ' 1 _ 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos)
open Ring.Endpoint (root)
open Ring.Lattice (wired harmonic_eq_wired)
open Ring.Lattice.Certificate (fourier_identify)
open Length.Weak (mem_left)

variable {K R N : ℕ} {b : ℝ}

private theorem quotient {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    (g : NonGaussian.Bridge.Graph V E) (f : V → Option (Option I)) (h : V → Option (Option J))
    (π : Option (Option I) → Option (Option J))
    (hπ : ∀ x, π (f x) = h x) (ha : π none = some none) (hb : π (some none) = none) :
    XY.fourier (Ring.identify g f).charge g.coupling
        (XY.evaluation none / XY.evaluation (some none)) ≤
      XY.fourier (Ring.identify g h).charge g.coupling
        (XY.evaluation none / XY.evaluation (some none)) := by
  have he : Ring.identify (Ring.identify g f) π = Ring.identify g h :=
    congrArg (Ring.identify g) (funext hπ : π ∘ f = h)
  have hu := fourier_identify (Ring.identify g f) π none (some none) 1
  rw [he, ha, hb, pow_one, pow_one] at hu
  rw [← XY.Current.fourier_inv (Ring.identify g h).charge,inv_div]
  exact hu

private theorem open_box (hK : 2 ≤ K) (hR : 1 ≤ R) (x : Site) :
    ‖x‖ < (K:ℝ)*R ↔ x ∈ box (K*R-1) := by
  have hk : 1 ≤ K*R := Nat.mul_pos (by omega) hR
  rw [← Nat.cast_mul]
  constructor
  · intro h
    by_contra hh
    have ht := NonGaussian.Residence.radius_gt_of_notMem hh
    exact h.not_ge (le_trans (Nat.cast_le.mpr (by omega)) (NonGaussian.Residence.radius_le_norm x))
  exact fun h => (mem_box_norm.mp h).trans_lt (Nat.cast_lt.mpr (by omega))

private def swap {I J : Type} (f : I → Option (Option J)) :
    Option (Option I) → Option (Option J)
  | none => some none
  | some none => none
  | some (some x) => f x

private theorem wires (hK : 2 ≤ K) (hR : 1 ≤ R) (hN : K*R ≤ N) (x : ↥(box N)) :
    swap (fun y : ↥(box N) => root K R y.val) (wiring R (K*R) N x) = root K R x.val ∧
    swap (fun y : ↥(box (K*R)) => some (some
        (⟨y.val,Cut.box_subset hN y.property⟩ : ↥(box N)))) (root K R x.val) =
      wiring R (K*R) N x := by
  have hh : R < K*R := lt_mul_of_one_lt_left hR hK
  by_cases hx : x.val ∈ box R
  · have hy := Cut.box_subset (show R ≤ K*R-1 by omega) hx
    have hw : wiring R (K*R) N x = some none := by
      rw [wiring,Ring.Patch.root,ite_eq_right (mt outside_iff.mp (not_not.mpr hy)),
        ite_eq_left (mem_left.mpr hx)]
    have hr : root K R x.val = none := ite_eq_left (mem_box_norm.mp hx)
    rw [hw,hr]
    exact ⟨rfl,rfl⟩
  by_cases hy : x.val ∈ box (K*R-1)
  · have hw : wiring R (K*R) N x = some (some x) := by
      rw [wiring,Ring.Patch.root,ite_eq_right (mt outside_iff.mp (not_not.mpr hy)),
        ite_eq_right (mt mem_left.mp hx)]
    have hr : root K R x.val = some (some
        (⟨x.val,Cut.box_subset (Nat.sub_le _ _) hy⟩ : ↥(box (K*R)))) := by
      rw [root,ite_eq_right (mt mem_box_norm.mpr hx),dite_eq_left ((open_box hK hR _).mpr hy)]
    constructor
    · simp only [hw,swap]
    simp only [hr,hw,swap]
  have hw : wiring R (K*R) N x = none := ite_eq_left (outside_iff.mpr hy)
  have hr : root K R x.val = some none := by
    rw [root,ite_eq_right (mt mem_box_norm.mpr hx),dite_eq_right (mt (open_box hK hR _).mp hy)]
  rw [hw,hr]
  exact ⟨rfl,rfl⟩

theorem wired_eq_score (hK : 2 ≤ K) (hR : 1 ≤ R) (hN : K*R ≤ N) :
    wired K R betaChi 1 = score R (K*R) N := by
  let g := freeGraph betaChi_pos.le (box N)
  let f (x : ↥(box N)) := root K R x.val
  have he : (Ring.Lattice.graph (box N) K R betaChi_pos.le).coupling = g.coupling := by
    funext e
    change Ring.Lattice.coupling K R betaChi _ = betaChi
    simp [Ring.Lattice.coupling]
  rw [← harmonic_eq_wired hK hR (Cut.box_subset hN) betaChi_pos.le, Ring.Endpoint.harmonic,
    pow_one,he]
  refine le_antisymm ?_ ?_
  · exact quotient g f (wiring R (K*R) N) (swap (fun y => some (some
      (⟨y.val,Cut.box_subset hN y.property⟩ : ↥(box N))))) (fun x => (wires hK hR hN x).2) rfl rfl
  · exact quotient g (wiring R (K*R) N) f (swap f) (fun x => (wires hK hR hN x).1) rfl rfl

theorem wired_le (hK : 2 ≤ K) (hR : 1 ≤ R) (hb : 0 ≤ b) (hc : b ≤ betaChi)
    (hN : K*R ≤ N) (j : ℕ) :
    wired K R b j ≤ (score R (K*R) N)^j := by
  rw [← wired_eq_score hK hR hN]
  refine le_trans (b := wired K R betaChi j) ?_ ?_
  · unfold wired
    simp only [XY.fourier_eq]
    exact XY.comparison _ (Ring.Lattice.graph (box (K*R)) K R hb).nonneg
      (Ring.Lattice.graph_mono (box (K*R)) K R hb hc) 1 _ 1
  rw [Ring.Lattice.wired_eq K R betaChi_pos.le, Ring.Lattice.wired_eq K R betaChi_pos.le,
    Ring.Endpoint.harmonic, Ring.Endpoint.harmonic, pow_one]
  exact Ring.harmonic_le_pow (Ring.identify (Ring.Lattice.graph _ K R betaChi_pos.le)
    (fun x => root K R x.val)) none (some none) j

open MeasureTheory
open Thermal.Dose.Transport (magnet)

/-- The original critical band reading has matching bounds. Every
harmonic on a weakened band obeys the corresponding upper power. -/
theorem wired_comparison {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A M : ℝ} {L : ℕ} (h : Length.Remote.Peaks A M L)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ K R : ℕ, 2 ≤ K → 1 ≤ R →
      c * (magnet ν (K*R) / magnet ν R) ≤ wired K R betaChi 1 ∧
      ∀ b ∈ Set.Icc (0:ℝ) betaChi, ∀ j : ℕ,
        wired K R b j ≤ (C * (magnet ν (K*R) / magnet ν R))^j := by
  obtain ⟨c,hc,C,hC,hu⟩ := harmonic_comparison h hν ht hA hM hL
  refine ⟨c,hc,C,hC,fun K R hK hR => ?_⟩
  have hN : K*R ≤ 4*(K*R) := by omega
  have he := hu R (K*R) _ hR (lt_mul_of_one_lt_left hR hK) le_rfl
  rw [wired_eq_score hK hR hN]
  exact ⟨he.1,fun b hb j => (wired_le hK hR hb.1 hb.2 hN j).trans
    (pow_le_pow_left₀ (score_nonneg ..) he.2 j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
