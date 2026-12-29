module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Multiplication by one train of separated time windows.
Every positive integral power of the field error has zero limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.Field.CorrelationFunction

variable {Q : FieldLaw 2} {K : Kernel 2} {m L : ℕ} {w : ℝ} {f : RealTest}

def cut (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ) (f : RealTest)
    (hf : HasCompactSupport ⇑f) : RealTest :=
  (hf.mul_left (f := fun x : Point 2 => mask L w a c n (x e))).toSchwartzMap
    (((smooth_mask L w a c n).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) e)).mul (f.smooth _))

theorem cut_support (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ) (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(cut L w a c e n f hf) ⊆ tsupport ⇑f :=
  tsupport_mul_subset_right (f := fun x : Point 2 => mask L w a c n (x e)) (g := ⇑f)

theorem cut_compact (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(cut L w a c e n f hf) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (cut_support ..)

theorem cut_error (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ)
    (hf : HasCompactSupport ⇑f) (x : Point 2) :
    (f - cut L w a c e n f hf) x = f x * (1 - mask L w a c n (x e)) := by
  change f x - mask L w a c n (x e) * f x = _
  rw [mul_sub,mul_one,mul_comm (f x)]

theorem moment_zero (hk : RepresentsCompactMoments Q K)
    (hm : 0 < m) (hl : 0 < L) (hw : 0 < w)
    (a c : ℝ) (e : Fin 3) (i : Fin 2) (hf : HasCompactSupport ⇑f) :
    Tendsto (fun n => ∫ ω, (ω (componentTest i (f - cut L w a c e n f hf)))^m ∂Q.toMeasure)
      atTop (𝓝 0) := by
  have hi := hk m (fun _ => i) (fun _ => f) (fun _ => hf)
  refine (integral_errors hm hl hw a c e hi.1).congr fun n => ?_
  have he := (hk m (fun _ => i) (fun _ => f - cut L w a c e n f hf)
    (fun _ => hf.sub (cut_compact ..))).2
  simp only [mixedMoment,Fin.prod_const] at he
  rw [he]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [cut_error,Finset.prod_mul_distrib,mul_assoc,errors])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
