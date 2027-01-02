module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Realized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Clear

/-! Charge signed measures only in selected slots while retaining the full joint test of the other slots. -/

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
variable [Fintype ι] [DecidableEq ι] {E : Type} [Fintype E]
    (S : Finset ι) (k : E → ℝ) (b : E → Input F u (r*(1/2+δ)) r D)
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {Q : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ}
    {c : ℝ}

def put (S : Finset ι) (x w : Input F u v r D) : Input F u v r D :=
  Action.reset Sᶜ w x

theorem put_update (x w : Z₀) (i : ι) (hi : i ∈ S) (y : N (Atom F u (v₀) r (D i))) :
    put S (update x i y) w = update (put S x w) i y :=
  Action.reset_update (by simpa only [mem_compl,not_not] using hi) _ _ _

theorem put_only (x y w : Z₀) (h : ∀ i ∈ S, x i = y i) :
    put S x w = put S y w := by
  funext i
  by_cases hi : i ∈ S
  · simp [put,Action.reset,hi,h i hi]
  simp [put,Action.reset,hi]

variable {g η}

theorem Realized.assess (ha : Realized g η D a) (hQ : Tested Q) (hc : 0 ≤ c)
    (he : ∀ x : Y₀, |∑ e, k e * Q (a (put S (insertions η x) (b e)))| ≤
      c * ∏ i ∈ S, charge η (D i) (x i)) (y : Z₀) :
    |∑ e, k e * Q (a (put S y (b e)))| ≤ c * ∏ i ∈ S, ‖y i‖ := by
  refine extend (zeroSample F u (v₀) r D) (fun i => charge η (D i))
    (fun i => charge_pos η (D i)) S
    (fun z => ∑ e, k e * Q (a (put S z (b e)))) hc ?_ ?_ ?_ y
  · intro x y h
    exact sum_congr rfl fun e _ => by rw [put_only S x y (b e) h]
  · intro x i hi
    refine jointly k (fun e y => Q (a (put S (update x i y) (b e)))) ?_
    intro e
    simp only [put_update S _ _ i hi]
    exact ha.test hQ _ _
  intro x
  have hx : priced (fun i => charge η (D i)) x = insertions η x :=
    funext fun i => (atom_charge η (D i) (x i)).symm
  rw [hx]
  exact he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
