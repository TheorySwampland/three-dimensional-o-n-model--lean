module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Route

/-! A retained graph is tested linearly in each signed measure and places every sampled slot at its recorded position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
variable {D : ι → Route}

local notation "Z₀" => Input F u (r*(1/2+δ)) r D
local notation "Y₀" => Sample F u (r*(1/2+δ)) r D

def insertions (η : Wide) (x : Sample F u v r D) : Input F u v r D :=
  fun i => atom η (D i) (x i)

def zeroSample (F : Frame κ) (u v r : ℝ) (D : ι → Route) : Sample F u v r D :=
  fun i => Action.base F u v r ∅ (D i).kind

variable [Fintype ι] [DecidableEq ι]

def placed (x : Y₀) := univ.biUnion (fun i => spot g (D i) (x i))

structure Realized (D : ι → Route)
    (a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B) : Prop where
  uses : Uses univ a
  points : ∀ x, ∃ y : Fiber F (v₀) r B,
    a (insertions η x) = Support.point η y ∧ nodes y.val = placed g x

variable {g η} {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}

theorem Realized.test (ha : Realized g η D a)
    {Q : Space F (v₀) r B →L[ℝ] ℝ} (hQ : Tested Q) (x : Z₀) (i : ι) :
    Tested (fun y => Q (a (update x i y))) :=
  ha.uses.test x i (mem_univ _) _ hQ

theorem Realized.linear (ha : Realized g η D a)
    {Q : Space F (v₀) r B →L[ℝ] ℝ} (hQ : Tested Q) (x : Z₀) (i : ι) :
    ∃ L : N (Atom F u (v₀) r (D i)) →L[ℝ] ℝ, ∀ y, Q (a (update x i y)) = L y := by
  obtain ⟨T,hT⟩ := ha.test hQ x i
  exact ⟨(N.eval (Atom F u (v₀) r (D i))).flip T,hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
