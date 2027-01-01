module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Width
import Mathlib.Tactic.Linarith

/-! Pass the common geometric cutoffs and the calibrated count to the physical packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Peak Peak.Curvature
open Rigid.Special.WallFilter (Polar Reading)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {D d P : ℝ} {z : Sample}


open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)

variable {g : Primitive.Control} {M a q t B L C : ℝ}
    {F : Frame} {H : Shell F.ν D g}


variable {e : ℝ}

theorem cost_mono {C' l : ℝ}
    (h : F.PairWindow H M a q l C P L) (hi : C ≤ C') :
    F.PairWindow H M a q l C' P L := by
  have hp := (exp_pos _).trans_le h.signal
  exact {h with count := fun u hu =>
      (h.count u hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hp.le) (exp_pos _).le)}

def bill {ν : Construction.Mesh.Grid.Law} {g : Primitive.Control}
    {D : ℝ} (H : Shell ν D g) (C P : ℝ) := max 1 (C + Unit.budget H.T g.cost P)

theorem bill_one {ν : Construction.Mesh.Grid.Law} {g : Primitive.Control}
    {D : ℝ} (H : Shell ν D g) (C P : ℝ) : 1 ≤ bill H C P :=
  le_max_left ..

def reach (F : Frame) (g : Primitive.Control) (L M : ℝ) :=
  ∃ (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (T : ℝ),
    Primitive.Access g F.ν Y O T ∧ T ≤ L ∧ ∀ y ∈ Icc L (F.t+M), Y y ∈ O

theorem packet (j : Unit.Primary F H M a q P (hole r M) C L)
    (h : Setup r g H.μ e) (w : Late r M B e) (hp : 0 < P)
    (hs : Sizes g r M a q P F.t B) (he : F.ρ = hole r M)
    (hu : H.P.U*F.ρ ≤ middle r M B) (hr : reach F g L M) :
    Packet (Unit.frame F B) H (shifted r M B) (M/2)
      (Unit.total a B P) q P (bill H C P) (small r M B) := by
  have hb := w.positive
  have hm := hs.margin F rfl
  have hi : B*F.ρ = middle r M B^2 := by rw [he,middle_sq hb]
  have hx := Unit.primary_primitive j hm hp
  have hw := Unit.primary_window j hm hp hu hi
  have hv := widths h w
  have hj : (Unit.frame F B).ρ = small r M B ^ 2 := by
    change F.ρ/B = _
    rw [← middle_div hb,div_pow,div_eq_div_iff hb.ne' (sq_pos_of_pos hb).ne']
    linarith only [congrArg (· * B) hi]
  have h₀ := (exp_pos _).trans_le hw.signal
  have h₁ := (Late.separation h w)
  refine ⟨hs.power,hp,bill_one ..,hs.time.1,hw.time,hs.small_range.1,h₁.1,
    hv.ratio,h₁.2,hv.thin,(one_le_exp (by linarith only [hv.domain.1])).trans hv.field,
    hv.edge,hv.window,hj,hx,?_,?_⟩
  · rw [← middle_div hb]
    exact ⟨fun T => hm.chain T w.size hx h₀.le j.polar j.reading,h₀,hs.slow,
      mul_nonneg g.rate.le hw.time,hw.signal,hw.inner,hw.smooth⟩
  obtain ⟨Y,O,T,h₂,h₃,h₄⟩ := hr
  rw [middle_div hb] at hw
  refine ⟨L,cost_mono hw (le_max_right ..),Y,O,T,h₂,h₃,?_⟩
  exact fun _ h₅ => h₄ _ ⟨h₅.1,h₅.2.trans hs.time.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
