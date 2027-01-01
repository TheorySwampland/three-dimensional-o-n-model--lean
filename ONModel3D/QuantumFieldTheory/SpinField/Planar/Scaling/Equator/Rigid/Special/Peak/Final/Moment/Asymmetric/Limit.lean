module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Rule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One polynomial threshold in the decay coefficient dominates the
uniform charges. The normalization constants are independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

structure Limit {S : Shell ν B G} (h : Rule S) (ε A β : ℝ) : Prop where
  excess : Excess h ε
  source : 1 ≤ A
  large : 10^16 ≤ β
  edge : (10^12:ℝ)^power ε ≤ β
  coupling : S.D ≤ β
  transfer : (h.C+3)*h.K ≤ β
  remote : 2*h.L*h.C ≤ β
  charge : h.U ≤ β
  mask : S.P.A ≤ β
  point : Fee.point S h.b ≤ β
  localPrice : Fee.bound S h.b A ≤ β
  dose : strength A 2 ≤ β
  restore : totalCost S h.b h.C ε * strength A 2 ≤ β
  joint : h.T*A^h.E ≤ β
  place : A*h.J ≤ β
  weak : h.C*(10^12:ℝ)^3*strength A (10*h.J) ≤ β
  mass : Center.total*h.C*A*h.J^(5/4:ℝ) ≤ β
  observer : G.cost*10^33 ≤ β^ε

theorem limit {S : Shell ν B G} {h : Rule S} (he : Excess h ε) :
    ∃ K ≥ (1:ℝ), ∀ A ≥ (1:ℝ), Limit h ε A (K*A^h.E) := by
  obtain ⟨T,hT,ht⟩ := local_cost S h.opening.unit.1
  have hh := (tendsto_rpow_atTop he.small.1).eventually_ge_atTop (G.cost*10^33)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (hh.and
    ((Filter.eventually_ge_atTop (10^16:ℝ)).and
    ((Filter.eventually_ge_atTop ((10^12:ℝ)^power ε)).and
    ((Filter.eventually_ge_atTop S.D).and
    ((Filter.eventually_ge_atTop ((h.C+3)*h.K)).and
    ((Filter.eventually_ge_atTop (2*h.L*h.C)).and
    ((Filter.eventually_ge_atTop h.U).and
    ((Filter.eventually_ge_atTop S.P.A).and
    ((Filter.eventually_ge_atTop (Fee.point S h.b)).and
    ((Filter.eventually_ge_atTop T).and
    ((Filter.eventually_ge_atTop ((2:ℝ)^(17/4:ℝ))).and
    ((Filter.eventually_ge_atTop (totalCost S h.b h.C ε * (2:ℝ)^(17/4:ℝ))).and
    ((Filter.eventually_ge_atTop h.T).and
    ((Filter.eventually_ge_atTop h.J).and
    ((Filter.eventually_ge_atTop (h.C*(10^12:ℝ)^3*(10*h.J)^(17/4:ℝ))).and
      (Filter.eventually_ge_atTop (Center.total*h.C*h.J^(5/4:ℝ))))))))))))))))))
  obtain ⟨ho,hl,he',hc,hu,hv,hp,hm,hq,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hK K le_rfl
  have hk : 1 ≤ K := by linarith only [hl]
  refine ⟨K,hk,fun A ha => ?_⟩
  have hA : A ≤ A^h.E := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ha h.E_pos
  have hP := zero_le_one.trans ha
  have hJ := zero_le_one.trans hk
  have hi := le_mul_of_one_le_right hJ (ha.trans hA)
  have hv' {x : ℝ} (hx : x ≤ K) := mul_le_mul hx hA hP hJ
  refine ⟨he,ha,hl.trans hi,he'.trans hi,hc.trans hi,hu.trans hi,hv.trans hi,hp.trans hi,
    hm.trans hi,hq.trans hi,(ht A ha).trans (hv' h₀),?_,?_,mul_le_mul_of_nonneg_right h₃
      (hP.trans hA),?_,?_,?_,ho.trans (rpow_le_rpow hJ hi he.small.1.le)⟩
  · exact (le_of_eq (by unfold strength; ring)).trans (hv' h₁)
  · exact (le_of_eq (by unfold strength; ring)).trans (hv' h₂)
  · exact (mul_comm ..).le.trans (hv' h₄)
  · exact (le_of_eq (by unfold strength; ring)).trans (hv' h₅)
  exact (le_of_eq (by ring)).trans (hv' h₆)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
