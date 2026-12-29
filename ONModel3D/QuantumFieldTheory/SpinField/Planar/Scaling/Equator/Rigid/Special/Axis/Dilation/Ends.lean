module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Opposite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both ends of the time axis give the same arcsine identities for every
heated local vector. The two ends determine the readings of all double cones
that are longer than the localization region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (tilted vertical mean HasCap AxisHeights)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Sector (DiskLaw)
open Vacuum (network)
open Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace

local notation "turn" => UniqueCFT.Geometry.Cone.turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t a s : ℝ} {x : E}

/-- The mean charge of all directions at time s. -/
def cost (K : Kinematics G) (T : Translation E) (R : ℝ → Motion E) (x : E) (s : ℝ) : ℝ :=
  mean fun θ => capCharge K (framed T R s θ x)

theorem cost_nonneg (K : Kinematics G) (T : Translation E) (R : ℝ → Motion E) (x : E) (s : ℝ) :
    0 ≤ cost K T R x s :=
  div_nonneg (integral_nonneg fun _ => capCharge_nonneg K _) UniqueCFT.Geometry.Cone.turn_pos.le

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

omit S in
theorem power_shift (p : Point) (x : E) (hx : x ∈ (along T unit).generatorDomain) :
    power T unit (T.op p x) = power T unit x := by
  let V := UniqueCFT.Modular.Table.translation T p
  have hc (q : Point) (y : E) : T.op q (T.op p y) = T.op p (T.op q y) := by
    have h := T.add q p
    rw [add_comm, T.add] at h
    exact (DFunLike.congr_fun h y).symm
  have hy : T.op p x ∈ (along T unit).generatorDomain := by
    have hl := ((T.op p).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0
      (hasDerivAt_energy (along T unit) hx)
    refine mem_generatorDomain_of_hasDerivAt _ (hl.congr_of_eventuallyEq ?_)
    exact .of_forall fun s => hc (s • unit) x
  refine (power_derivative hy).unique ((power_derivative hx).congr_of_eventuallyEq ?_)
  exact .of_forall fun s => by
    dsimp only
    rw [hc]
    exact congrArg Complex.im (V.inner_map_map x _)

include K in
theorem power_mirror (x : E) (hx : x ∈ (along T unit).generatorDomain) (h : Probe S ρ τ x)
    (hτ : 0 < τ) :
    power T unit ((mirror G.base).act x) = power T unit x := by
  let J := mirror G.base
  have hy : J.act x ∈ (along T unit).generatorDomain := by
    obtain ⟨A,_,he⟩ := S.probe_mirror K hτ.le h
    rw [he]
    exact S.heat_time hτ _
  refine (power_derivative hy).unique ((power_derivative hx).congr_of_eventuallyEq ?_)
  refine .of_forall fun s => ?_
  dsimp only
  have ht : T.op (s • unit) (J.act x) = J.act (T.op (-(s • unit)) x) := by
    rw [S.mirror_translate]
    congr 1
    simp [reflect, unit]
  have hi := (UniqueCFT.Modular.Table.translation T (s • unit)).inner_map_map
    (T.op (-(s • unit)) x) x
  have hz : UniqueCFT.Modular.Table.translation T (s • unit) (T.op (-(s • unit)) x) = x :=
    DFunLike.congr_fun (T.mul_neg _) x
  rw [hz] at hi
  rw [ht, J.inner_eq, ← hi]
  rfl

include K in
/-- One end of the axis, for any vector of the class in its own frame. -/
private theorem cap (hch : Chart (network G)) (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x)
    (ht : 0 < t) (hv : ∀ a, t ≤ a → UniqueCFT.Entropy.Sector.Admits G x (vertical a))
    {b : ℝ} (hb : (∀ θ, UniqueCFT.Entropy.Sector.Admits G x (tilted 0 t θ)) →
      Integrable (fun θ => reading G x (tilted 0 t θ)) turn → Integrable (face G x t) turn →
      mean (face G x t) = power T unit x / 2 * (t-0) →
      mean (fun θ => reading G x (tilted 0 t θ)) = b) :
    HasCap (fun a => reading G x (vertical a)) t b := by
  have hq := hv t le_rfl
  have hle (θ : ℝ) : cone (tilted 0 t θ) ⊆ wedge t 0 θ := by
    rw [tilted_zero ht]
    exact cap_wedge t θ
  have hc (θ : ℝ) : UniqueCFT.Entropy.Sector.Admits G x (tilted 0 t θ) :=
    Regular.between hq (S.probe_face hτ hx t θ)
      (G.net.mono (cone_anti (tilted_le_vertical ht zero_le_one θ))) (G.net.mono (hle θ))
  obtain ⟨hi,hm⟩ := S.face_mean K hτ hx ht hq
  have hci := cap_integrable ht hq hc hi fun θ =>
    Regular.mono (hc θ) (S.probe_face hτ hx t θ) (G.net.mono (hle θ))
  exact (angular hch (S.probe_constants K hτ hx) ht hv hc hci (hb hc hci hi hm)).hasCap
    (vertical_monotone ht hv) (fun a ha => vertical_continuous ht hv ha)

/-- The exact readings of all long double cones on the time axis. -/
theorem heights (hD : DiskLaw G) (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G) (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hx : Probe S ρ τ x) :
    AxisHeights (2*ρ) (power T unit x / 2) (cost K T R x) (lineValue G x) := by
  have hch : Chart (network G) := Vacuum.chart K hD hP hY (S.turn π).vacuum
    (fun V hV => by rw [(S.turn π).image V hV, Turn.rotate_pi])
  have hd : x ∈ (along T unit).generatorDomain := by
    obtain ⟨A,_,he⟩ := id hx
    rw [he]
    exact S.heat_time hτ.1 _
  have hframe (s t θ : ℝ) : framed T R t θ (T.op (-(s • unit)) x) = framed T R (s+t) θ x := by
    unfold framed
    rw [add_smul, neg_add, add_comm (-(s • unit)), T.add]
    rfl
  refine ⟨by positivity, cost_nonneg K T R x, fun s t ht => ?_, fun s t ht => ?_⟩
  · have hp : 0 < t := by linarith
    let y := T.op (-(s • unit)) x
    have hy := S.probe_shift hτ.1.le (-(s • unit)) hx
    have he (a : ℝ) (ha : t ≤ a) := S.lower_end (s := s)
      (S.probe_tip hτ hx s (ht.trans_le ha) (hp.trans_le ha))
    have hcap := S.cap K hch hτ hy hp (fun a ha => (he a ha).1)
      (b := power T unit x / 2 * t - cost K T R x (s+t) / t) (fun hc hci hi hm => by
        rw [power_shift _ x hd] at hm
        refine mean_of_gap hp hi hm hci (q := fun θ => capCharge K (framed T R (s+t) θ x)) ?_
        intro θ
        rw [← hframe]
        exact S.forward_gap K hp (S.probe_face hτ hy t θ) (hc θ))
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := hcap h
    refine ⟨h₁.congr hp (fun a ha => (he a ha).2) rfl, ?_, ?_⟩
    · intro u hu v hv huv
      have := h₂ hu hv huv
      dsimp only at this
      rwa [(he u hu).2, (he v hv).2] at this
    · intro a ha
      refine (h₃ a ha).congr (fun u hu => (he u hu.1).2.symm) (he a ha).2.symm
  · have hp : 0 < t := by linarith
    let y := (mirror G.base).act (T.op (-(s • unit)) x)
    have hy₀ := S.probe_shift hτ.1.le (-(s • unit)) hx
    have hy := S.probe_mirror K hτ.1.le hy₀
    have hd₀ : T.op (-(s • unit)) x ∈ (along T unit).generatorDomain := by
      obtain ⟨A,_,he⟩ := id hy₀
      rw [he]
      exact S.heat_time hτ.1 _
    have he (a : ℝ) (ha : t ≤ a) := S.upper_end (s := s) K (hp.trans_le ha)
      (S.probe_tip hτ hx (s-a) (ht.trans_le ha) (hp.trans_le ha))
    have hcap := S.cap K hch hτ hy hp (fun a ha => (he a ha).1)
      (b := power T unit x / 2 * t - cost K T R x (s-t) / t) (fun hc hci hi hm => by
        rw [S.power_mirror K _ hd₀ hy₀ hτ.1, power_shift _ x hd] at hm
        refine mean_of_gap_neg hp hi hm hci (q := fun θ => capCharge K (framed T R (s-t) θ x)) ?_ ?_ ?_
        · intro θ
          rw [show s - t = s + -t from sub_eq_add_neg s t, ← hframe]
          exact S.reverse_gap K hp (S.probe_face hτ hy t (-θ)) (hc (-θ))
        · intro θ
          unfold face
          rw [UniqueCFT.Cap.wedge_periodic t 0 θ]
        · intro θ
          have ht' : tilted 0 t (θ+2*π) = tilted 0 t θ := by
            funext y
            simp only [tilted, Real.cos_add_two_pi, Real.sin_add_two_pi]
          dsimp only
          rw [ht'])
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := hcap h
    refine ⟨h₁.congr hp (fun a ha => (he a ha).2) rfl, ?_, ?_⟩
    · intro u hu v hv huv
      have := h₂ hu hv huv
      dsimp only at this ⊢
      rwa [(he u hu).2, (he v hv).2] at this
    · intro a ha
      exact (h₃ a ha).congr (fun u hu => (he u hu.1).2.symm) (he a ha).2.symm

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
