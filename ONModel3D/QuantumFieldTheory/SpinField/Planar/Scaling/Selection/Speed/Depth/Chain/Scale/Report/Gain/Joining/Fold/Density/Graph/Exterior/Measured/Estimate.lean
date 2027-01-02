module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Bill
import Mathlib.Tactic.Abel

/-! Apply the same endpoint loss to the two rows of the bordered system and to the centered marked reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Filter Real WordJet Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open scoped Matrix Classical Topology

variable {κ : Type} [Fintype κ] {δ A C D : ℝ} {j n T k : ℕ}

variable {F : Frame κ} {b : Book κ} {G : Sphere → Matrix κ κ Direction}
    {L : Space Direction →ₗ[Direction] Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction} {g : Sphere}
    {X : Space Direction} {a : Direction}


theorem matrix_bill {ι : Type} (hδ : 0 < δ) (h : Affordable κ δ T)
    {q : ℕ → Sphere} {M : ℕ → Matrix κ ι Direction}
    (hb : ∀ j < T, Bounded F b G U (q j) T k δ A D)
    (hf : ∀ i, Falls k T C δ (fun j u => M j u i)) (i : ι) :
    testNorm k 1 ((∑ j ∈ range T, lost F b G U (q j) T j ᵥ* M j) i) ≤
      exp (A+D+C-δ/2*T) := by
  rw [Finset.sum_apply]
  exact bill hδ h hb (hf i)

theorem upper_bill (hδ : 0 < δ) (h : Affordable κ δ T)
    (hb : ∀ j ≤ T, Bounded F b G U (sphere F.ratio g j) T k δ A D)
    (hf : ∀ i, Falls k T C δ (fun j u => feedback F b L G g j u i)) (i : κ) :
    testNorm k 1 ((clock F b G U g T 0 -
      ∑ j ∈ range T, clock F b G U g T ((F.long*(j+1):ℕ):ℤ) ᵥ* feedback F b L G g j -
        tail F b L G U g T ᵥ* G g) i) ≤ exp (A+D+C-δ/2*T) := by
  rw [upper,sub_right_comm,sub_self,zero_sub,Pi.neg_apply,map_neg_eq_map]
  exact matrix_bill hδ h (q := fun j => sphere F.ratio g (j+1))
    (fun j hj => hb (j+1) hj) hf i

theorem lower_bill (hδ : 0 < δ) (h : Affordable κ δ T)
    (hb : ∀ j ≤ T, Bounded F b G U (sphere F.ratio g j) T k δ A D)
    (hf : ∀ i, Falls k T C δ (fun j u => hollow F b L G g j u i))
    (he : total F U g T 1 = 0) (i : Fin 1) :
    testNorm k 1 (((∑ j ∈ range T, clock F b G U g T ((F.long*j:ℕ):ℤ) ᵥ*
      hollow F b L G g j) - (fun _ : Fin 1 => -bare F b L G U g T)) i) ≤
        exp (A+D+C-δ/2*T) := by
  rw [lower F b L G U g T he,add_sub_cancel_left]
  exact matrix_bill hδ h (q := sphere F.ratio g) (fun j hj => hb j hj.le) hf i

theorem swing_bill (hδ : 0 < δ) (h : Affordable κ δ T)
    (hb : ∀ j ≤ T, Bounded F b G U (sphere F.ratio g j) T k δ A D)
    (hf : Falls k T C δ (swing F b L G g X a)) (he : total F U g T 1 = 0) :
    testNorm k 1 (total F U g T X -
      ((∑ j ∈ range T, (masked F b L G U g X j - a * masked F b L G U g 1 j)) +
        ∑ j ∈ range T, clock F b G U g T ((F.long*j:ℕ):ℤ) ⬝ᵥ swing F b L G g X a j)) ≤
        exp (A+D+C-δ/2*T) := by
  rw [fixed F b L G U g X T he a,sub_right_comm,sub_self,zero_sub,map_neg_eq_map]
  exact bill hδ h (q := sphere F.ratio g) (fun j hj => hb j hj.le) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
