module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Converge

/-! Identify the selected color word with the menu for every
coordinate of a measured product, even with arbitrary normal masses
in all other coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
    (e : Fin n ↪ Grid m)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Acceleration.Support (point single toSingle Fiber)
open Mark.Tree (nodes mem_nodes)
variable {O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}
open Acceleration.Menu (Signal Fits Size picked location)
open Letter.Period.Magnetic.Report (colors colors_apply)
open Letter.Period.Magnetic.Initial (projected)
variable {p : Flow.Pattern} {j i b k : ℕ} (s : Signal A F u Δ σ)
    {γ : ℝ} {h : Slot.Room F u θ γ}
open Letter.Period.Magnetic.Initial.Place (Invariant act Substitute)
open Letter.Period.Magnetic.Initial.Window (shrink)
open Acceleration.Support (toSlot originEquiv slot)
open Letter.Period.Magnetic.Recovery (Exterior)
variable (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hv : (scale F ℓ).val/2 < 1/2) {W : Flow.Family}
    (hw : Exterior F ((scale F ℓ).val/2) W)
variable {V : Finset Site}
    (P : ContinuousMultilinearMap ℝ
      (fun _ : ↥V => Space F ((scale F ℓ).val/2) (scale F ℓ).val {0}) ℝ)

include hi in
theorem match_menu (h : Slot.Room F u θ γ) (hs : Size F r j i)
    (hf : Fits F u r m j i p) (hc : clearance F r m j i p)
    (he : r/(width m:ℝ)*F.ratio.val^k = (scale F i).val) (hk : k ≠ 0)
    (hb : Substitute h o s.R)
    (hY : ∑ a, s.input b a = vacuum F u θ)
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hp : Pass ℓ θ h.fit.one hv o P)
    (y : ↥V → Space F (r/2) r {0}) (x : ↥V) :
    ∑ w, P.toContinuousLinearMap y x (word ℓ D h.upper h.fit.one θ (s.input b) w) *
          s.weight r m j i b k p w =
      P.toContinuousLinearMap y x (Acceleration.Menu.clip (r/2) r
        (Acceleration.Menu.wordGraph h p r m j i (s.vector j i b k))) := by
  let G := word ℓ D h.upper h.fit.one θ (s.input b)
  let c := s.weight r m j i b k p
  have eq (L : Space F (r/2) r {0} →L[ℝ] ℝ) :
      (∑ w, L (G w) * c w) = L (∑ w, c w • G w) := by
    rw [map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine (eq _).trans (hp _ _ ?_ y x)
  intro w hw
  rw [← eq]
  exact magnetic ℓ D θ s o hi hv hw h hs hf hc he hk hb hY hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
