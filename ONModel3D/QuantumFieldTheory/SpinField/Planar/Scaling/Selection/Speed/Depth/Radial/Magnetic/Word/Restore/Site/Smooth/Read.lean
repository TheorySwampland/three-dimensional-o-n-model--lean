module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Pivot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Spin

/-! Use the same exterior vector for every normalized interior window on
one punctured sphere. This keeps differences visible before taking norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Letter.Packet.Field.Annulus (band)
open Shear.Net.Window (unitTest unit_apply unit_compact unit_support place_unit)
variable {c z : Point 2} {w R : ℝ}

open Recovery.Strong.Magnetic (info)
open Shear.Net.Window (Atom placed radial interior_of_valid)
open Spherical (Inner Outer outward inward)
open Spherical.Cell (spin spinRow spin_square)
open Meet.Marker (Second)
variable {G : Reference.Source} {f g : Field 2 → ℝ} {u v : Hall K δ}
    (hg : Reference.Generates G μ) (p : Pivot c y w R)

def external (s : Data μ K δ) (hg : Reference.Generates G μ) (p : Pivot c y w R)
    {g : Field 2 → ℝ} (hm : Measurable[info (band y R)] g) (h : MemLp g 2 μ.toMeasure) :
    Outer s (offset c w) p.sphere :=
  ⟨h.toLp g,Current.Lattice.Unique.regionSpace_le_outer s.products δ
    (U := band y R) (offset c w) p.sphere p.outer (Spherical.support_lp hg h hm)⟩

def View (s : Data μ K δ) (hg : Reference.Generates G μ) (p : Pivot c y w R)
    (f : Field 2 → ℝ) (v : Hall K δ) : Prop :=
  MemLp f 2 μ.toMeasure ∧ ∀ g : Field 2 → ℝ, ∀ hm : Measurable[info (band y R)] g,
    ∀ h : MemLp g 2 μ.toMeasure, (∫ ω, f ω * g ω ∂μ.toMeasure) =
      ⟪v,outward s (offset c w) p.sphere (external s hg p hm h)⟫

namespace View

variable {s hg p}

theorem second (h : View s hg p f v) {B : ℝ} (hb : ‖v‖ ≤ B) :
    Second μ.toMeasure (shadow μ f y R) B := by
  refine Dual.second ?_ h.1 ((norm_nonneg _).trans hb)
  intro g hm hv
  rw [h.2 g hm hv]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hb (Spherical.outward_norm s (offset c w) p.sphere (external s hg p hm hv))
      (norm_nonneg _) ((norm_nonneg _).trans hb))

theorem smul (h : View s hg p f v) (a : ℝ) : View s hg p (a • f) (a • v) := by
  refine ⟨h.1.const_smul a,fun g hm hv => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,h.2 g hm hv,real_inner_smul_left]

theorem sub (h : View s hg p f v) (h' : View s hg p g u) : View s hg p (f-g) (v-u) := by
  refine ⟨h.1.sub h'.1,fun z hm hz => ?_⟩
  simp only [Pi.sub_apply,sub_mul]
  have he := integral_sub (h.1.integrable_mul hz) (h'.1.integrable_mul hz)
  simp only [Pi.mul_apply] at he
  rw [he,h.2 z hm hz,h'.2 z hm hz,inner_sub_left]

end View

theorem view_spin (hφ : Concentrated φ L) (i : Fin 2) :
    View s hg p (spin (placeTest δ p.sphere (offset c w) φ) i)
      (radial K δ (singleton φ i)) := by
  let a : Atom := ⟨singleton φ i,interior_of_valid (hφ.valid i)⟩
  have hp : placed s.products δ (offset c w) p.sphere a ∈ Inner μ (offset c w) p.sphere := by
    rw [Spherical.Inner,Spherical.placed_total s]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self a))
  let P : Inner μ (offset c w) p.sphere := ⟨_,hp⟩
  have he : placed s.products δ (offset c w) p.sphere a =ᵐ[μ.toMeasure]
      spin (placeTest δ p.sphere (offset c w) φ) i := by
    filter_upwards [Shear.Net.Law.product_ae s.products
      (a.val.place δ p.sphere (offset c w)).tests] with ω hω
    refine hω.trans ?_
    change (∏ _ : Fin 1, spin (placeTest δ p.sphere (offset c w) φ) i ω) = _
    rw [Fin.prod_univ_one]
  refine ⟨Spherical.Cell.mem (spin_square s _ i),fun g hm h => ?_⟩
  have hv := Spherical.pairing s (offset c w) p.sphere P (external s hg p hm h)
  rw [Spherical.inward_single s _ _ P a rfl] at hv
  exact (Spherical.inner_ae he h.coeFn_toLp).symm.trans hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
