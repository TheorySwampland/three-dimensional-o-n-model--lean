module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Term
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compare both rows with the desired coefficient matrices. The boundary values incur an inverse error only on the unprojected physical row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


variable (h : Room κ T A) (hδ : 0 < δ) (ht : Affordable κ δ T)
    (hb : ∀ j ≤ T, Bounded F b G U (sphere F.ratio g j) T k δ A A)
    {D : Matrix κ κ Direction} {P : ℕ → Matrix κ κ Direction}
    {C : ℕ → Matrix κ (Fin 1) Direction}
include h hδ ht hb

set_option maxHeartbeats 1400000 in
theorem first_cost (hd : Entries (testNorm k 1) D (exp A))
    (hi : Entries (testNorm k 1) (G g - D) (exp Z))
    (hc : ∀ j < T, Entries (testNorm k 1) (P j) (exp (A-δ*j)))
    (he : ∀ j < T, Entries (testNorm k 1) (bridge F b L G g j - P j) (exp Z)) (i : κ) :
    testNorm k 1 ((current F b G U g T - (∑ j ∈ range T,
      current F b G U (sphere F.ratio g (j+1)) T ᵥ* (P j * D)) - tail F b L G U g T ᵥ* D) i) ≤
      exp (3*A+Z)+exp (6*A+(2*A+Z))+exp (A+A+3*A-δ/2*T) := by
  have h₀ := hb 0 (Nat.zero_le _)
  rw [origin] at h₀
  have h₁ (j : ℕ) (hj : j < T) :
      Entries (testNorm k 1) ((bridge F b L G g j-P j)*D) (exp (2*A+Z)) := by
    have hh := block h (he j hj) hd (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add,← Real.exp_add,show A+(Z+A) = 2*A+Z by ring] at hh
    exact hh
  have h₂ (u : κ) : Falls k T (3*A) δ (fun j v => (P j*D) v u) := by
    intro j hj v
    have hh := block h (hc j hj) hd (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add,← Real.exp_add,show A+(A-δ*j+A) = 3*A-δ*j by ring] at hh
    exact hh v u
  rw [first_row,Pi.sub_apply,Pi.add_apply]
  refine (map_sub_le_add ..).trans (add_le_add
    ((map_add_le_add ..).trans (add_le_add (start h hδ h₀ hi i) ?_)) ?_)
  · exact all_short h hδ (q := fun j => sphere F.ratio g (j+1))
      (fun j hj => hb (j+1) hj) h₁ i
  exact matrix_bill hδ ht (q := fun j => sphere F.ratio g (j+1))
    (fun j hj => hb (j+1) hj) h₂ i

theorem last_cost (hc : ∀ j < T, ∀ u v, testNorm k 1 (C j u v) ≤ exp (A-δ*j))
    (he : ∀ j < T, ∀ u v, testNorm k 1 ((hollow F b L G g j - C j) u v) ≤ exp Z)
    (h₀ : total F U g T 1 = 0) (i : Fin 1) :
    testNorm k 1 (((∑ j ∈ range T, current F b G U (sphere F.ratio g j) T ᵥ* C j) -
        (fun _ : Fin 1 => -bare F b L G U g T)) i) ≤
      exp (A+A+A-δ/2*T)+exp (6*A+Z) := by
  rw [last_row F b L G U g T C h₀,Pi.sub_apply]
  refine (map_sub_le_add ..).trans (add_le_add ?_ ?_)
  · exact matrix_bill hδ ht (q := sphere F.ratio g) (fun j hj => hb j hj.le)
      (fun v j hj u => hc j hj u v) i
  exact all_short h hδ (q := sphere F.ratio g) (fun j hj => hb j hj.le) he i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
