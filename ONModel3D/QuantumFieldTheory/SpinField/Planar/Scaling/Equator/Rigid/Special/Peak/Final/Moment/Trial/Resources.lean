module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Late
import Mathlib.Tactic.Linarith

/-! All geometry-dependent budgets enter the interpolation through a single polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Variation (Power)
open Filter

variable {ν : Construction.Mesh.Grid.Law} {U E : ℝ}

structure Resources (Y : Shell ν B G) (C H D E K U : ℝ) : Prop where
  costs : ∀ R ≥ U, Budget Y C H R
  base : 2000 ≤ U
  inner : Power U 1 D
  outer : Power U 1 E
  mass : Power U 1 K
  margin : 8*Y.W ≤ U
  near : Power U 1 (Near.factor Y.η)
  regular : H ≤ U

theorem resources (Y : Shell ν B G) (C H : ℝ) (hd : 0 ≤ D) (he : 0 ≤ E) (hk : 0 ≤ K) :
    ∀ᶠ U : ℝ in atTop, Resources Y C H D E K U := by
  obtain ⟨R,hr⟩ := eventually_atTop.1 (available Y C H)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (2000:ℝ),
    eventually_ge_atTop D,eventually_ge_atTop E,eventually_ge_atTop K,
    eventually_ge_atTop (8*Y.W),eventually_ge_atTop (Near.factor Y.η),eventually_ge_atTop H]
    with U hu hU hD hE hK hw hF hh
  exact ⟨fun _ hv => hr _ (hu.trans hv),hU,Power.base hU hd hD,Power.base hU he hE,
    Power.base hU hk hK,hw,Power.base hU (Near.factor_pos Y.small.1).le hF,hh⟩

namespace Resources
variable {Y : Shell ν B G} (h : Resources Y C H D E K U)
include h

theorem inner_price : Near.factor Y.η * (D*(U^12)^2) * (8*K) ≤ U^32 := by
  have hu := Power.base h.base (zero_le_one.trans h.inner.one) le_rfl
  have h₈ : Power U 1 8 := Power.const h.base (by norm_num) (by norm_num)

  exact (((h.near.mul (h.inner.mul ((hu.pow 12).pow 2))).mul
    (h₈.mul h.mass)).weaken (by norm_num : 1+(1+1*12*2)+(1+1) ≤ 32)).bound

theorem outer_price : 16*K*E ≤ U^32 := by
  have h₁₆ : Power U 1 16 := Power.const h.base (by norm_num) (by norm_num)
  exact (((h₁₆.mul h.mass).mul h.outer).weaken (by norm_num : 1+1+1 ≤ 32)).bound

theorem threshold : U ≤ U^32 := by
  exact le_self_pow₀ h.inner.one (by norm_num)

end Resources
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
