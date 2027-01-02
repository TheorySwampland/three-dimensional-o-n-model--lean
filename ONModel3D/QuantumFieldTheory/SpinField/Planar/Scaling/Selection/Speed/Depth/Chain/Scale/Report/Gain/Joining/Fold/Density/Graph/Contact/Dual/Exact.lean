module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Dual.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Measured

/-! A point change holds against every outer polynomial in the original finite law. Apply it at the very same center, after transposing all the preceding cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)
    (b : Book κ) (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (g : Sphere) (X : Space J)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable [Fintype κ] (u : Column J) (a : Color J)
    (A : Sphere → Fin 2 → Space J →ₗ[J] J) (c : Fin 2)

local notation "R" => against L X

theorem expanded (T : ℕ)
    (h : ∀ n < T, ∀ d Y, against L Y (u.ratio (F.sink n g) • u.point (F.sink (n+1) g) d) =
      against L Y (u.point (F.sink n g) d)) :
    measured F L g u a A c T X =
      ∑ n ∈ range T, contribution F b L G g X u a A c n (T-n) := by
  apply contributions
  rw [decompose]
  refine sum_congr rfl fun n hn => add_eq_left.mpr (sum_eq_zero fun d _ => ?_)
  rw [weighted,LinearMap.smul_apply,← back_eq,map_sub,h n (mem_range.mp hn) d,sub_self,
    smul_zero,mul_zero]

open Critical Reference WordJet
open QFTInfra.Foundation (Point)
open Reconcile.Dynamic (dual)
open PowerSeries (constantCoeff)
open TreeJet (Model)

variable [DecidableEq κ] {E I Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype E] [Fintype I]
    (N : Tuning κ) (mark : Fin 2 → E → ℝ) (U : ℤ → Expansion ℕ E Z) (s j : ℕ) (x : Z)
    (site : Point 2 → I) (Q : Model (I → E))
    (X₀ : Sphere → Fin 2 → Space Direction)
    (m : Sphere → ℕ → Fin 2 → Fin 2 → Bool → Direction)
    (A₀ : Sphere → Fin 2 → Space Direction →ₗ[Direction] Direction)
    (a₀ : Color Direction) (Y : Space Direction)

local notation "V₀" => letter F mark U s j x site
local notation "L₀" => Limb.reader Q V₀
local notation "U₀" => Touch.measured F N mark U s j x X₀ m

set_option maxHeartbeats 2800000 in
theorem measured_expansion (hp : Flow.Slot.Placement F (1/3))
    (hg : ∃ i : ℤ, g.2.val = F.period^i) (T : ℕ)
    (hu : ∀ n < T,
      constantCoeff (Ratio.weight F mark U s j x (phase F N (F.sink n g)) F.long) ≠ 0) :
    measured F L₀ g U₀ a₀ A₀ c T Y =
      ∑ n ∈ range T, contribution F b L₀ (dual b L₀) g Y U₀ a₀ A₀ c n (T-n) := by
  apply expanded
  intro n hn d B
  have he := point_change F N mark U s j x site hp (F.sink n g)
    (Room.power_bottom hg n) (hu n hn) d
  rw [sink_add] at he
  rw [against_apply,against_apply,Limb.reader_apply,Limb.reader_apply,map_mul,map_mul,map_smul]
  exact congrArg (fun Z => Q.law (Limb.place V₀ B * Z)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
