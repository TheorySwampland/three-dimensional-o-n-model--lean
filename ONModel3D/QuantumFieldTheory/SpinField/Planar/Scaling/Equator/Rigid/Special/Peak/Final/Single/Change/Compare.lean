module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Change.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Meet the two fields by adding positive increments. Large increments use just the absolute upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

variable {ω' : Point 2 → ℝ}

private theorem join {R T α β p q : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : t ∈ Icc (0:ℝ) T) (hp : |p| ≤ R) (hq : |q| ≤ R)
    (h : t ≤ 1/4 → |p-α| ≤ K*t ∧ |q-β| ≤ K*t ∧ |α-β| ≤ L*T) :
    |p-q| ≤ (8*R + 2*K + L)*T := by
  have hT := ht.1.trans ht.2
  have hR := (abs_nonneg _).trans hp
  rcases le_or_gt t (1/4) with hh|hh
  · obtain ⟨h₁,h₂,h₃⟩ := h hh
    rw [show p-q = ((p-α)-(q-β))+(α-β) by ring]
    refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
      (add_le_add h₁ h₂)) h₃).trans ?_)
    linarith only [mul_nonneg hR hT,mul_le_mul_of_nonneg_left ht.2 hK]
  exact (abs_sub ..).trans ((add_le_add hp hq).trans
    (by linarith only [mul_le_mul_of_nonneg_left (hh.le.trans ht.2) hR,
      mul_nonneg hK hT,mul_nonneg hL hT]))

def leftCost (B H U : ℝ) := 8*H + 2*H^2 + U*B*H
def jointCost (B H U : ℝ) := 16*H^2 + 6*H^3 + U*B*(2*H^2)


namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h


theorem compare_left (hf : Base s f) (hg : Base s g) (hc : Counts F s u a D ω)
    (hc' : Counts F s u a D ω') (hu : 0 ≤ U)
    (hd : |F.correction u 0 ω - F.correction u 0 ω'| ≤ U*a*d) (he : Step f g d) :
    |F.one u 0 f ω - F.one u 0 g ω'| ≤ leftCost B H U*a*d := by
  obtain ⟨v,hv,j,k,hj,hk,he⟩ := he
  have hp := h.station.slice.size
  have hh := h.unit
  have hb := s.field
  have ha := h.actual_one hf.positive (at_zero hf) hc
  have ha' := h.actual_one hg.positive (at_zero hg) hc'
  refine (join (α := F.one u 0 (affine f j v) ω) (β := F.one u 0 (affine g k v) ω')
    (show 0 ≤ H*(H*a) by positivity) (show 0 ≤ U*a*B*H by positivity)
    hv ha ha' ?_).trans_eq (by unfold leftCost; ring)
  intro hv'
  have hv'' : v ∈ Icc (0:ℝ) (1/4) := ⟨hv.1,hv'⟩
  refine ⟨by rw [abs_sub_comm]; exact h.one_change hf hj hc hv'',
    by rw [abs_sub_comm]; exact h.one_change hg hk hc' hv'',?_⟩
  rw [show affine g k v = affine f j v from he.symm]
  exact (h.length_one (hf.increment hj (d := v)
    ⟨hv.1,by linarith only [hv']⟩).1 hd).trans_eq (by ring)

theorem compare_joint (hf : Base s f) (hg : Base s g) (hc : Counts F s u a D ω)
    (hc' : Counts F s u a D ω') (hu : 0 ≤ U)
    (hd : |F.correction u 0 ω - F.correction u 0 ω'| ≤ U*a*d) (he : Step f g d)
    (hx : x ≠ 0) :
    |legMean F u f ω x - legMean F u g ω' x| ≤ jointCost B H U*a*weight u x*d := by
  obtain ⟨v,hv,j,k,hj,hk,he⟩ := he
  have hp := h.station.slice.size
  have hh := h.unit
  have hb := s.field
  have hw := weight_one h.station.pos x
  have ha := h.actual_joint hf.positive (at_zero hf) hc hx
  have ha' := h.actual_joint hg.positive (at_zero hg) hc' hx
  refine (join (α := legMean F u (affine f j v) ω x) (β := legMean F u (affine g k v) ω' x)
    (show 0 ≤ 3*H^3*a*weight u x by positivity)
    (show 0 ≤ U*a*B*(2*H^2)*weight u x by positivity)
    hv ha ha' ?_).trans_eq (by unfold jointCost; ring)
  intro hv'
  have hv'' : v ∈ Icc (0:ℝ) (1/4) := ⟨hv.1,hv'⟩
  refine ⟨by rw [abs_sub_comm]; exact h.change hf hj hc hx hv'',
    by rw [abs_sub_comm]; exact h.change hg hk hc' hx hv'',?_⟩
  rw [show affine g k v = affine f j v from he.symm]
  exact (h.length_joint (hf.increment hj (d := v)
    ⟨hv.1,by linarith only [hv']⟩).1 hx hd).trans_eq (by ring)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
