module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Remap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Spin

/-! An internal sign acts on all graph coordinates, including those
outside the physical support. The sign therefore passes through each of
the two multilinear assemblies on the full normed space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
variable (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

def Total (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E) : Prop :=
  ∀ x, Spherical.Projection.Carrier.total (f x) = Polarity.neg (Spherical.Projection.Carrier.total x)

def Packet (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) : Prop :=
  ∀ z, f (enter S P (place z)) = enter S P (place (Polarity.neg z))

variable (hf : Total f) (hp : Packet f S P) {I J : Type} {q : I → Atlas.Space} {s : ℝ}

include hf hp in
theorem pool [Fintype J] [Nonempty J] (M : Model F) (q : I → Atlas.Space) (s : ℝ)
    (t : Finset I) (x : J → W₀) :
    f (collect M q s t S P J x) = collect M q s t S P J (fun j => f (x j)) := by
  change f (enter S P (place (Reflected.project M q s t
    (M.collect s J (fun j => Spherical.Projection.Carrier.total (x j)))))) =
    enter S P (place (Reflected.project M q s t
      (M.collect s J (fun j => Spherical.Projection.Carrier.total (f (x j))))))
  rw [hp _,← Reflected.project_neg,Convolution.neg_collect]
  exact congrArg (fun z => enter S P (place (Reflected.project M q s t (M.collect s J z))))
    (funext fun j => (hf _).symm)

include hf hp in
theorem gather [DecidableEq I] (M : Model F) (q : I → Atlas.Space) (s : ℝ)
    (t : Finset J) (site : J → Finset I) (hn : t.Nonempty) (x : ↥t → W₀) :
    f (Carrier.gather M q s S P t site hn x) =
      Carrier.gather M q s S P t site hn (fun j => f (x j)) := by
  let : Nonempty ↥t := hn.to_subtype
  unfold Carrier.gather
  split
  · rfl
  exact pool f S P hf hp M q s _ x

include hf hp in
theorem assign {hb : 0 < b} {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    (h : Registration.Route hb t y) (hn : 0 < n) (hb' : 4 ≤ b)
    (ht : (contact (n*b) A ha).Connected t) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (x : W₀) :
    f (Carrier.assign h hn hb' ht hA hL S P x) =
      Carrier.assign h hn hb' ht hA hL S P (f x) := by
  have hs := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hn hb) : 0 < ((n*b:ℕ):ℝ))
  rw [Convolution.assign_total hn hb' hA hL S P h ht hs,
    Convolution.assign_total hn hb' hA hL S P h ht hs,hp _,Convolution.neg_reprice,
    ← Reflected.project_neg,hf _]

include hf hp in
theorem assembly [Fintype J] [Nonempty J] (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b)
    {t : J → Finset (Cell (n*b))} (ht : ∀ j, (contact (n*b) A ha).Connected (t j))
    (hA : 16 ≤ A) (hL : A ≤ 3*M.radius) (y : Finset (Cell n)) (x : J → W₀) :
    f (Carrier.assemble hn hb' hb ht hA hL S P y x) =
      Carrier.assemble hn hb' hb ht hA hL S P y (fun j => f (x j)) := by
  let B₀ j := Model.bundle hn hb' hb (ht j) hA hL
  change f (enter S P (place (Reflected.project M Cell.center ρ y
    (M.collect ρ J (fun j => B₀ j (Spherical.Projection.Carrier.total (x j))))))) =
    enter S P (place (Reflected.project M Cell.center ρ y
      (M.collect ρ J (fun j => B₀ j (Spherical.Projection.Carrier.total (f (x j)))))))
  rw [hp _,← Reflected.project_neg,Convolution.neg_collect]
  refine congrArg (fun z => enter S P (place (Reflected.project M Cell.center ρ y
    (M.collect ρ J z)))) (funext fun j => ?_)
  have hs := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hn hb) : 0 < ((n*b:ℕ):ℝ))
  unfold B₀
  rw [Convolution.bundle_total hn hb' hA hL hb (ht j) hs,
    Convolution.bundle_total hn hb' hA hL hb (ht j) hs,
    Convolution.neg_reprice,← Reflected.project_neg,hf _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign
end
