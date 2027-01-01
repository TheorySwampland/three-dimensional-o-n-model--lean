module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response

/-! Integrate the bulk and the opposite region of a closed template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    {H : Family → Sphere → J}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (h : ∀ {a : Family × Sphere}, Room.SoundAt F N F.bound a → atPlace u x D M π T A.density a = H a.1 a.2)
    (hz : ∀ {w : Family}, Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0)
    (ha : Room.Ample F N F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))

open Motor (capped measurable_capped opposite measurableSet_opposite)
variable {w : Family} {q : Sphere}

def Integral (F : Frame κ) (N : Tuning κ) (w : Family) (H : Family → Sphere → J)
    (Z : Set (Point 2)) (a : J) : Prop :=
  ∀ μ : Dual ℝ J,
    let g := F.around N.fine w
    let v y := ((g y).2.val^3)⁻¹ * μ (H w (g y))
    IntegrableOn v Z ∧ μ a = ∫ y in Z, v y

include hx h₀ h hz hf hp in
theorem bulk (hs : Room.Spacious F N F.bound) (hw : Room.Housed F N w q) :
    Integral F N w H {y | ((w,q),y) ∈ F.bulkSet N}
      (result D M π T u x A.bulk (w,q)) := by
  exact region D M π T A.density A.density_weight Prod.fst measurable_fst
    (F.bulkSet N) (F.measurableSet_bulkSet N) (fun p => expense F.ratio.val p.1.2)
    ((measurable_size _).comp measurable_fst) (fun p => size_pos _ p.1)
    (F.diagram.pull Prod.fst measurable_fst) hx h₀ (w,q) (v := w) rfl rfl (hs.bulk hf hp hw) h hz

def cap (k : Bool) (b : Fin F.ends.count) :=
  F.denseAt A.density A.density_weight N.fine (capped F k b) (measurable_capped k b)
    (opposite F N k b) (measurableSet_opposite k b) (fun _ => 1) measurable_const
    (fun _ => one_pos) F.hulled

include hx h₀ h hz ha hf hp in
theorem window {k : Bool} (hw : Room.Pane F k w q) (b : Fin F.ends.count) :
    Integral F N (capped F k b (w,q)) H {y | ((w,q),y) ∈ opposite F N k b}
      (result D M π T u x (cap A k b) (w,q)) := by
  exact region D M π T A.density A.density_weight (capped F k b) (measurable_capped k b)
    (opposite F N k b) (measurableSet_opposite k b) (fun _ => 1) measurable_const
    (fun _ => one_pos) F.hulled hx h₀ (w,q) (v := pad w q) rfl rfl (ha.opposite_region hf hp hw b) h hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
