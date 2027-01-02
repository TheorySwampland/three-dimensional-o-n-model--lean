module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate
import Mathlib.Tactic.Abel

/-! Normalize a diagram once at its breadth. At every offset the leading affine term is kept, including the empty and off-chart families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide) {ρ : ℝ}

abbrev Row := ℤ × Flow.Family

def stamp (F : Frame κ) (b : Row) : ℤ := Flow.period F.ratio.val F.period b.2 + b.1

theorem measurable_stamp (F : Frame κ) : Measurable (stamp F) :=
  ((Flow.measurable_period _ _).comp measurable_snd).add measurable_fst

def fee (F : Frame κ) (u : Wide) (ρ : ℝ) (b : Row) :=
  ρ^(stamp F b).natAbs / Flow.load F.ratio.val F.cost u.val b.2

theorem fee_pos (F : Frame κ) (hρ : 0 < ρ) (b : Row) : 0 < fee F u ρ b :=
  div_pos (pow_pos hρ _) (Flow.load_pos F.ratio.property F.cost_pos _ _)

def site (F : Frame κ) (u : Wide) : Flow.Site F.ratio.val F.cost 1 Row where
  width := fun _ => u.width
  family := Prod.snd
  factor := fun b => (Flow.load F.ratio.val F.cost u.val b.2)⁻¹
  width_measurable := measurable_const
  family_measurable := measurable_snd
  factor_measurable := ((Flow.measurable_load _ _).comp (measurable_const.prodMk measurable_snd)).inv
  nonneg := zero_le_one
  positive := fun _ => u.nonneg
  pays := fun p => by
    have h := Flow.load_pos F.ratio.property F.cost_pos u.val p.2
    rw [show u.width.val = u.val by rfl,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

def slope (F : Frame κ) (u : Wide) : Table.Map F.Tone →L[ℝ] Table.Map Row :=
  ((site F u).linear F.ratio.property F.cost_pos F.period_pos).comp (F.inject u.width)

def start : Table.Map Row :=
  (site F u).read F.ratio.property F.cost_pos F.period_pos (F.put o u.width 0)

theorem decompose (z : Table.Map F.Tone) :
    start o u + slope F u z =
      (site F u).read F.ratio.property F.cost_pos F.period_pos (F.put o u.width z) := by
  have he : F.put o u.width z = F.put o u.width 0 + F.inject u.width z := by
    simp only [Flow.Frame.put,map_sub,map_zero]
    abel
  rw [he,start,Flow.Site.read,Flow.Site.read,map_add,← add_assoc]
  rfl

def ordinary (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (T : F.Tables) : Table.Map Row :=
  weigh (measurable_stamp F) hρ
    ((site F u).read F.ratio.property F.cost_pos F.period_pos T)

theorem ordinary_apply (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (T : F.Tables) (b : Row) :
    ordinary u hρ T b =
      fee F u ρ b * Flow.value F.cost F.period_pos T u.width b.2 := by
  rw [ordinary,weigh_apply,Flow.Site.read_apply,fee,div_eq_mul_inv,mul_assoc]
  rfl

theorem ordinary_analytic (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (T : F.Tables) :
    AnalyticAt ℝ (ordinary u hρ) T :=
  ((weigh (measurable_stamp F) hρ).analyticAt _).comp
    ((site F u).read_analytic F.ratio.property F.cost_pos F.period_pos T)

theorem stationary (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (z : Table.Map F.Tone) :
    ordinary u hρ (F.put o u.width z) =
      weigh (measurable_stamp F) hρ (start o u) +
        (weigh (measurable_stamp F) hρ).comp (slope F u) z := by
  rw [ContinuousLinearMap.comp_apply,← map_add,decompose]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
