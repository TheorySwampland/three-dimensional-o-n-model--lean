module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Reverse

/-! A common balanced translation supplies a uniformly sized physical
hole for each sufficiently long consecutive real segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory Meet.Reading
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Planar.Recovery.Strong.Magnetic (info)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Classical ENNReal RealInnerProductSpace

theorem center_bound {m s : ℕ} {z : Site} (hz : z ∈ box (radius m s)) :
    ‖embed z‖ ≤ (width m:ℝ)^s/2 := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (width_radius m s)
  have hw : (width (radius m s):ℝ) = 2*(radius m s:ℝ)+1 := by simp [width]
  rw [hw,Nat.cast_pow] at he
  rw [embed_norm]
  exact (mem_box_norm.mp hz).trans (by linarith only [he])

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m n : ℕ}

theorem common_predictions (v : Model Q Δ m A) (k : ℕ) {q : ℕ} (x : Fin q → Site) :
    ∃ a ∈ box (radius m k), ∀ (i : Fin q) (start s : ℕ), start+s ≤ k → 2*q+2 ≤ s →
      let y := ancestor m start (x i+a)
      let z := residue m s y
      let D := clearance m (2*q+2) s
      ‖embed z‖ ≤ (width m:ℝ)^s/2 ∧
      ∀ (n : ℕ), (n:ℝ) ≤ D → ∀ (f : (↥(box n) → A) → ℝ)
        (T : Finset Site) (g : (↥T → A) → ℝ),
        ∃ Z : Field 2 → ℝ,
          Measurable[info (Annulus.beyond (embed z) (D/2))] Z ∧
          (∃ B : ℝ, ∀ ω, |Z ω| ≤ B) ∧
          (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → lpNorm Z p (normalizedLaw Q).toMeasure ≤
            lpNorm ((Hilbert.tests v.q).expand T g) p v.q.toMeasure) ∧
          ⟪realSegment v y s ((Hilbert.tests v.q).expand (box n) f),
            (Hilbert.tests v.q).expand T g⟫ =
          ∫ ω, mean v.W n f (Annulus.move (embed z) ω) * Z ω ∂(normalizedLaw Q).toMeasure := by
  have hm : 1 ≤ m := by
    have hw : 2 < (width m:ℝ) := v.wide
    by_contra! h
    have hz : m = 0 := by omega
    norm_num [hz,width] at hw
  obtain ⟨a,ha,h⟩ := common_segment hm k x
  refine ⟨a,ha,fun i start s hs hL => ?_⟩
  obtain ⟨hz,hole⟩ := h i start s hs hL
  refine ⟨center_bound hz,fun n hn f T g => ?_⟩
  simpa only [realSegment_eq] using
    translated_prediction v (show 1 ≤ s by omega) _ (clearance_pos ..).le hn hole f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
