module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Normalized
import Mathlib.Tactic.Positivity

/-! The finite-volume word has the same global second moment
bound, with a different tariff. Its external cutoff only enters
the identity with the actual tilted lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : Frame} {z : Fin m → Site}
    {X : Observable} {f : Point 2 → ℝ} (v : Fin m → Symbol)

theorem discrete_second (h : Tariff F X δ C B D β) (hf : Hollow δ M (F.position ∘ z) f)
    (hB : 0 < B) (hD : 0 < D) (hb : β ∈ Ioo (1/2:ℝ) (3/4)) (n : ℕ) :
    Second (points n) (second β (B^m * amountPerLeg D β δ M ^ n) n)
      (discrete F X v z (ratio f)) := by
  have hd := hf.size.1
  refine hf.moment hb (pow_pos hB m) (L := D * (δ/128)^(-β)) (by positivity)
    (W := word F X v z) ?_ (fun _ ha => h.bound v ha)
  exact (discrete_measurable F X v z hf.measurable_ratio n).aestronglyMeasurable

def term (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site)
    (f : Point 2 → ℝ) (n : ℕ) :=
  (∫ x, discrete F X v z (ratio f) x ∂points n) / n.factorial

theorem term_eq (F : Frame) (X : Observable) (z : Fin m → Site) (hf : Holes δ R M (F.position ∘ z) f)
    (n : ℕ) :
    term F X v z f n = expansion F X v z f R n := by
  have ht : (∫ x, discrete F X v z (ratio f) x ∂points n) =
      ∫ x : Config 2 n, discrete F X v z f x :=
    transfer (fun x => ratio_product f x (word F X v z x))
  rw [term,ht,expansion,← volume_restrict,setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun x hx => Classical.byContradiction fun he => hx (discrete_supported v hf X n he)

theorem term_bound (h : Tariff F X δ C B D β) (hf : Hollow δ M (F.position ∘ z) f)
    (hB : 0 < B) (hD : 0 < D) (hb : β ∈ Ioo (1/2:ℝ) (3/4)) (n : ℕ) :
    ‖term F X v z f n‖ ≤ majorant (B^m) (amountPerLeg D β δ M) β n :=
  coefficient_bound (mul_pos (pow_pos hB m)
    (pow_pos (amountPerLeg_pos hD hf.size.1 hf.positive β) n))
    (discrete_second v h hf hB hD hb n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
