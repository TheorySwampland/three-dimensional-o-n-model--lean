module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Loss
import Mathlib.Tactic.Abel

/-! Keep the entire original record unchanged. The correction is a linear combination of short front templates only, with coefficients read from the same two crests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Centered

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Touch (through)
open scoped Classical Matrix

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] (F : Frame κ) (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J) (g : Sphere) (X : Space J) (a : J)

def correction (n : ℕ) : Space J :=
  through F b L G g n (X-a • (1 : Space J)) - (X-a • (1 : Space J))

theorem crest_sub (n : ℕ) :
    crest F b L G g (X-a • 1) n = swing F b L G g X a n := by
  funext i
  simp only [swing,Pi.sub_apply,Pi.smul_apply,crest,map_sub,map_smul,smul_eq_mul]

theorem correction_sum (n : ℕ) :
    correction F b L G g X a n =
      -∑ j ∈ range n, ∑ i, ((G (sphere F.ratio g j) *ᵥ swing F b L G g X a j) i) •
        b.front J (sphere F.ratio g j) i := by
  induction n with
  | zero => simp [correction,through]
  | succ n ih =>
    rw [Finset.sum_range_succ,← crest_sub F b L G g X a n]
    unfold correction at *
    rw [through,LinearMap.comp_apply]
    let Y := X-a • (1 : Space J)
    change (through F b L G g n Y - ∑ i,
      ((G (sphere F.ratio g n) *ᵥ crest F b L G g Y n) i) •
        b.front J (sphere F.ratio g n) i) - Y = _
    rw [sub_right_comm,ih]
    abel

theorem masked_sub (U : Sphere → Space J →ₗ[J] J) (n : ℕ)
    (h₀ : U (sphere F.ratio g n) 1 = 0) :
    masked F b L G U g X n - a * masked F b L G U g 1 n =
      U (sphere F.ratio g n) X + U (sphere F.ratio g n) (correction F b L G g X a n) := by
  simp only [masked,correction,map_sub,map_smul,smul_eq_mul,h₀,mul_zero,sub_zero]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Centered
end
