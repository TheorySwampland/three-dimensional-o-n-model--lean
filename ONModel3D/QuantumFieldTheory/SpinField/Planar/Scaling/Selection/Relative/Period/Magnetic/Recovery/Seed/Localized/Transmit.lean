module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Linarith

/-! Pass a vanishing ordinary exterior observation to every surrounding cut through a normal linear test on local graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open UniqueCFT.Rigidity.Arc (Jet)
open Full (Normal tests testAt)
open Slot (Mass Room point)

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    {F : Network.Flow.Frame κ} {η : Wide} {q γ : ℝ}
    {n : ℕ} {P : Probes n F q} {R : Family → Jet ℂ n}
    {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {π : J →+* Jet ℂ n}
    (h : Room F q η γ)
    (g : Full.Chart η P R)

def Relays (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (π : J →+* Jet ℂ n) (P : Probes n F q) (η : Wide) : Prop :=
  ∀ O, Book.Remote F O → ∀ x : Slot.Local F q, testAt (P O) (point η x) =
    π (L (b.state L D F (join O x.val)))

def NullAt (π : J →+* Jet ℂ n) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (η : Wide) (v : Values n (Mass F q))
    (V : Space J →ₗ[J] J) : Prop :=
  ∃ f : Mass F q → Jet ℂ n, Full.Normal (Full.tests F q) f ∧
    (∀ x : Slot.Local F q, f (point η x) = π (V (b.state L D F x.val))) ∧
    (∑ i, f (v i) * basis n i) = 0

variable {v : Values n (Mass F q)} {V : Space J →ₗ[J] J}

theorem NullAt.multiply (a : J) (hv : NullAt π b L D η v V) :
    NullAt π b L D η v (a • V) := by
  obtain ⟨f,hf,hx,he⟩ := hv
  refine ⟨fun x => f x * π a,hf.mul _,fun x => ?_,?_⟩
  · dsimp only
    rw [hx,LinearMap.smul_apply,smul_eq_mul,map_mul,mul_comm]
  simp_rw [mul_right_comm (f _) (π a)]
  rw [← sum_mul,he,zero_mul]

theorem extend_null (hv : V ∈ distant L)
    (hs : ∀ O, SeparatedWord O → NullAt π b L D η v (view L O)) :
    NullAt π b L D η v V := by
  induction hv using Submodule.span_induction with
  | mem V hV =>
    obtain ⟨O,hO,rfl⟩ := hV
    exact hs O hO
  | zero =>
    refine ⟨fun _ => 0,fun T =>
      ⟨0,Submodule.zero_mem _,fun x => by rw [map_zero,_root_.zero_apply]⟩,
      fun x => by rw [LinearMap.zero_apply,map_zero],by simp⟩
  | add V W _ _ hv hw =>
    obtain ⟨f,hf,hx,he⟩ := hv
    obtain ⟨g,hg,hy,hu⟩ := hw
    refine ⟨fun x => f x + g x,?_,fun x => by dsimp only; rw [hx,hy,LinearMap.add_apply,map_add],
      by simp only [add_mul,sum_add_distrib,he,hu,add_zero]⟩
    intro T
    obtain ⟨a,ha,ht⟩ := hf T
    obtain ⟨b,hb,hs⟩ := hg T
    exact ⟨a+b,Submodule.add_mem _ ha hb,
      fun x => by rw [map_add,ht,hs,_root_.add_apply]⟩
  | smul c V _ hv => exact hv.multiply c

variable (hr : Relays b L D π P η)

include g h hr

theorem plain_null {O : Family} (hO : Book.Remote F O) (hp : Plain O)
    (hv : pair (P O) v = 0) : NullAt π b L D η v (view L O) := by
  refine ⟨testAt (P O),Full.normal_test (g.normal O),fun x => ?_,(Full.pair_sum _ _).symm.trans hv⟩
  rw [hr O hO,b.socket_read L D h.fit h.upper hO x.property (b.socket_plain L D h.fit hO hp)]

theorem transmit (p : Slot.Placement F q)
    (hs : ∀ O, SeparatedWord O → ∃ O' : Family, Book.Remote F O' ∧ Plain O' ∧
      pair (P O') v = 0 ∧ ∃ a : J, view L O = a • view L O')
    (O : Family) (hO : Book.Remote F O) : pair (P O) v = 0 := by
  obtain ⟨V,hV,ht⟩ := socket b L D h p hO
  have hv : NullAt π b L D η v V := by
    refine extend_null hV (fun w hw => ?_)
    obtain ⟨u,hu,hu',hz,a,he⟩ := hs w hw
    rw [he]
    exact (plain_null h g hr hu hu' hz).multiply a
  obtain ⟨f,hf,hx,he⟩ := hv
  have hh := (Full.normal_test (g.normal O)).ext hf (Full.points _ _ η) (fun x => by
    rw [hr O hO,b.socket_read L D h.fit h.upper hO x.property ht,hx])
  rw [Full.pair_sum,hh,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
