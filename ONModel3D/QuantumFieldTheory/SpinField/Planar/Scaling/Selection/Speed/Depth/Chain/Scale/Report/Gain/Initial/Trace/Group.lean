module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Geometry

/-! Pack a stationary letter law into disjoint blocks. Relative separation transfers at exactly the same exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Readout (Reads Separated expect)
open scoped Classical
open Stress.Fixed.Construction.Mesh.Root
open Block (region width)
open Recovery.Layer.Band.Tree (child child_mem combine)
open Meet.Reading (event measurable_event)

variable {A : Type} {m : ℕ} {S : Finset Site} {d c J κ α D : ℝ}

/-- The ordered word of daughters at every site. -/
def cells (m : ℕ) (w : Site → A) (i : Site) : Word A m := fun j => w (child m i j)

theorem cells_read {f : (Site → Word A m) → ℝ} (hf : Reads S f) :
    Reads (region 0 m S) (f ∘ cells m) := by
  refine ⟨fun x y he => ?_,fun _ => hf.pos _,fun _ => hf.unit _⟩
  refine hf.support fun i hi => funext fun j => he _ ?_
  exact Block.mem_region.mpr (by rw [Block.mem_tile.mp (child_mem m i j)]; exact hi)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {x : Letters (Word A m)} {r : Route A (Word A m)}

omit [Fintype A] [Nonempty A] in
theorem cells_pack (p : Letters A) (m : ℕ) : Packed p (p.map (cells m)) := by
  have hm : Measurable (cells (A := A) m) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  intro S y
  have he : (cells m) ⁻¹' event S y = event (region 0 m S) ((pack m S).symm y) := by
    ext w
    change pack m S ((region 0 m S).restrict w) = y ↔
      (region 0 m S).restrict w = (pack m S).symm y
    exact ((pack m S).eq_symm_apply).symm
  change (p.toMeasure.map (cells m)).real (event S y) =
    p.toMeasure.real (event (region 0 m S) ((pack m S).symm y))
  rw [map_measureReal_apply hm (measurable_event S y),he]

theorem Packed.mean (a : Packed p x) {f : (Site → Word A m) → ℝ} (hf : Reads S f) :
    expect x f = expect p (f ∘ cells m) := by
  obtain ⟨g,hg⟩ := Carrier.Spin.read_word hf.support
  change (∫ w, f w ∂x.toMeasure) = ∫ w, f (cells m w) ∂p.toMeasure
  simp_rw [hg]
  rw [Meet.Bulk.cylinder,← a.sum]
  exact (Meet.Bulk.cylinder p (fun y => g (pack m S y))).symm

private theorem grouped_ratio {r t : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (h : (r:ℝ)+1 ≤ u*t) (m : ℕ) : (combine r m:ℝ)+1 ≤ u*combine t m := by
  have hm : m+1 ≤ width m := by unfold width; omega
  simp only [combine,Nat.cast_add,Nat.cast_mul]
  calc
    _ ≤ ((r:ℝ)+1)*width m := by
      rw [add_assoc,add_mul,one_mul]
      exact add_le_add le_rfl (by exact_mod_cast hm)
    _ ≤ u*t*width m := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hu

theorem Packed.separated (a : Packed p x) (h : Separated p d c J) :
    Separated x d c J := by
  refine ⟨h.pos,h.small,h.gap,h.power,?_⟩
  intro i r t V f g hf hg hd hl
  rw [a.mean (hf.mul hg),a.mean hf,a.mean hg]
  have hu : Reads (window (combine r m) (width m • i)) (f ∘ cells m) := by
    rw [window,← Reflect.Lift.region_move]
    exact cells_read hf
  have hv : Disjoint (region 0 m V) (window (combine t m) (width m • i)) := by
    rw [window,← Reflect.Lift.region_move]
    exact Reflect.Lift.region_disjoint m hd
  exact h.test hu (cells_read hg) hv (grouped_ratio (Real.rpow_nonneg h.pos.le _) hl m)

theorem Fixed.of_push {K : Channel (width m) A} (hK : Meet.Mixing.Interior K)
    (hr : r.kernel = Meet.Terminal.rule hK 0) (hk : K.push p = p)
    (hh : Homogeneous p) (hl : Lower p κ) (hs : Shielded r p α D) :
    Fixed m r κ α D p := by
  refine ⟨hh,hl,fun x hx => ?_,hs⟩
  funext S y
  rw [hr,outputTable,← hx.sum (fun w => ∏ i, (Meet.Terminal.rule hK 0 (w i)).mass (y i)),
    ← Meet.Bulk.cylinder p (fun v => ∏ i, (Meet.Terminal.rule hK 0 (pack m S v i)).mass (y i))]
  exact (congrArg (fun z => entries z S y) hk.symm).trans (K.entries_push p S y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
