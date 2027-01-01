module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Passage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The common threshold absorbs fixed constants, including the
normalization price and the inverse sensor aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

structure Choice (T : Design ν G) (m : ℕ) (p C : ℝ) where
  A : ℝ
  D : ℝ
  E₀ : ℝ
  H : ℝ
  N : ℝ
  Z : ℝ
  large : 1 ≤ A
  inner : 0 < D
  far : 1 ≤ E₀
  price : 1 ≤ H
  unit : 1 ≤ Z
  minimum : exp 20 ≤ Z
  cost : E₀ ≤ Z
  p_range : p ∈ Ioc (0:ℝ) T.e
  ordinary : ∀ j, 0 < j → j ≤ m →
    uniformPrice (power T.n T.Y.η T.α) (4*T.Y.P.C^2) j H
  shifted : ∀ j, 0 < j → j ≤ m →
    uniformPrice (Shift.exponent T.Y.σ) (4*T.Y.P.C^2) j H
  order : ∀ F : Frame, ν = F.ν → Rated F (m+1) A
  resources : ∀ R ≥ Z, Resources T.Y C (holderPrice T.K) D E₀ (T.Y.P.C^2) R
  near : Endpoint.nearCost T.Y ≤ Z
  exchange : ∀ (F : Frame) (he : ν = F.ν) (w : Window) (M a q₀ l : ℝ),
    Packet F (Eq.ndrec (motive := fun ν => Shell ν T.B G) T.Y he) w M a q₀ p C l → 8*w.v ≤ 1 →
      F.NearExchange (Eq.ndrec (motive := fun ν => Shell ν T.B G) T.Y he) M a w.v D p
  distant : ∀ (F : Frame) (he : ν = F.ν) (w : Window) (M a q₀ l d : ℝ), N ≤ M →
    Packet F (Eq.ndrec (motive := fun ν => Shell ν T.B G) T.Y he) w M a q₀ p C l → Widths w G T.Y.μ T.e d M →
    ∀ ρ L c x, Range 1 ρ L c x d → ∀ Ω, Shape 1 ρ L c Ω →
    Ends F w a Ω L c x (radiusCost E₀ T.P ρ L c x) E₀ T.α

theorem widen_price {j : ℕ} (h : uniformPrice p K j U) (hu : U ≤ V) :
    uniformPrice p K j V := by
  intro w L c x b r F C H hf hL A hA v hv
  exact (h H hf hL A hA v hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) H.nonneg)

theorem choose (T : Design ν G) (m : ℕ) (hp : p ∈ Ioc (0:ℝ) T.e)
    (hC : 1 ≤ C) : Nonempty (Choice T m p C) := by
  obtain ⟨A,hA,ha⟩ := flux_order T.optic.free (m+1)
  obtain ⟨D,hD,hd⟩ := Near.passage T.Y C
  obtain ⟨E₀,hE,N,hN⟩ := T.distant p hp C hC
  have hs := T.Y.holder.1
  have hK : 0 ≤ 4*T.Y.P.C^2 := by positivity
  obtain ⟨H,hH,hh⟩ := common m (power_pos _ T.Y.small.1 T.pos) hK
  obtain ⟨H',_,hh'⟩ := common m
    (show 0 < Shift.exponent T.Y.σ by unfold Shift.exponent; positivity) hK
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Trial.resources T.Y C (holderPrice T.K) hD.le
    (zero_le_one.trans hE) (sq_nonneg T.Y.P.C))
  let Z := max E₀ (max (exp 20) (max U (Endpoint.nearCost T.Y)))
  refine ⟨⟨A,D,E₀,max H H',N,Z,hA,hD,hE,hH.trans (le_max_left ..),
    hE.trans (le_max_left ..),(le_max_left ..).trans (le_max_right ..),
    le_max_left ..,hp,fun j h₁ h₂ => widen_price (hh j h₁ h₂) (le_max_left ..),
    fun j h₁ h₂ => widen_price (hh' j h₁ h₂) (le_max_right ..),
    fun F he => ⟨hA,ha F he⟩,fun R hr => hU R (le_trans ?_ hr),?_,?_,hN⟩⟩
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  · exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  intro F he w M a q₀ l h hv
  subst ν
  exact hd rfl h hv

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
