module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Band
import Mathlib.Tactic.Linarith

/-! The sign average of an insertion template has the same projection
through energy three. Its mixed reading therefore gives the same stress
entry when the template scale tends to zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian Filter MeasureTheory
open Critical.Interaction (OrthogonalLaw)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary Good vector_eq_state inner_vector_ext)
open Planar.Stress.Insertion.Radial.Mirror (Neutral Balanced)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (action action_state action_starProjection factor)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

private def signTurn (j : Fin 2) : Group3 := (1,⟨1,fun i => decide (i = j)⟩)

private theorem square (j : Fin 2) : signTurn j * signTurn j = 1 := by
  refine Prod.ext (mul_one _) (Signed.ext (mul_one _) fun i => ?_)
  exact Bool.xor_self (decide (i = j))

variable (s : System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))

private theorem sign_state (j : Fin 2) (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) :
    action s ho (signTurn j) (Planar.Stress.Insertion.Radial.state (magneticExtension (normalizedKernel Q)) Δ l x) =
      (∏ i, if l i = j then (-1:ℝ) else 1) •
        Planar.Stress.Insertion.Radial.state (magneticExtension (normalizedKernel Q)) Δ l x := by
  have he : (Recovery.Letter.Restart.Symmetry.matrix (signTurn j).1).mulVec ∘ x = x :=
    funext fun i => (Recovery.Letter.Restart.Symmetry.matrix_point (1 : Signed (Fin 3)) (x i)).trans rfl
  rw [action_state s ho _ l hx,he]
  simp only [factor,signTurn,Signed.sign,decide_eq_true_eq]
  rfl

private theorem sign_fixed (j : Fin 2) {v : space Q Δ} (hv : Neutral v) :
    action s ho (signTurn j) v = v := by
  have hs : action s ho (signTurn j) (action s ho (signTurn j) v) = v := by
    have h := congrArg (fun g => action s ho g v) (square j)
    simp only [map_mul,map_one] at h
    exact h
  apply inner_vector_ext
  intro a
  rw [← (action s ho (signTurn j)).inner_map_map (action s ho (signTurn j) v),hs,
    vector_eq_state,sign_state s ho j _ a.good,real_inner_smul_right]
  by_cases h : Balanced a.label
  · rw [h j,one_mul]
  have hz := (hv a.label).1 h a.point a.good (by simpa using a.good)
  rw [zero_mul] at hz
  rw [hz,mul_zero]

private theorem state_recolor (j : Fin 2) {Z : Table} (hZ : Z ∈ Clean (Inner 0 1)) :
    Table.state (normalizedKernel Q) Δ (recolor j Z) =
      action s ho (signTurn j) (Table.state (normalizedKernel Q) Δ Z) := by
  refine clean_induction (p := fun Z => Table.state (normalizedKernel Q) Δ (recolor j Z) =
    action s ho (signTurn j) (Table.state (normalizedKernel Q) Δ Z)) hZ
    (fun w hw hi => ?_) (by simp)
    (fun _ _ h₁ h₂ => by simp only [map_add,h₁,h₂])
    (fun _ _ h => by simp only [map_smul,h])
  rw [recolor_word,map_smul,state_word,sign_state s ho j _ (good_points hw hi w.equivFin.symm)]
  refine congrArg (· • _) ?_
  rw [← Finset.prod_attach]
  exact (Equiv.prod_comp w.equivFin.symm (fun u : w => if u.val.1 = j then (-1:ℝ) else 1)).symm

include ho in
private theorem even_low (j : Fin 2) {v : space Q Δ} (hv : Neutral v) {Z : Table}
    (hZ : Z ∈ Clean (Inner 0 1))
    (hl : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ Z) = v) :
    cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (evenPart j Z)) = v := by
  have he (w : space Q Δ) : action s ho (signTurn j) (cut s.geometry.conformal s.geometry.bounded 3 w) =
      cut s.geometry.conformal s.geometry.bounded 3 (action s ho (signTurn j) w) :=
    action_starProjection s ho 3 (signTurn j) w
  rw [evenPart,map_smul,map_add,map_smul,map_add,state_recolor s ho j hZ,← he,hl,
    sign_fixed s ho j hv,← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

theorem balanced_limit (S : Scene hν s T W κ M δ m X U K Λ)
    {x : Point 2} {z : Config 2 n} (hx : Free₀ R₀ (Fin.cons x z)) (η : Fin n → Mark) (i j : Fin 3) :
    Tendsto (fun e => Λ (place x (scaled Δ e (balanced (W i j))) * array Δ W (fun _ => e) η z))
      (𝓝[>] 0) (𝓝 (tensorAt Λ Δ W η z x i j)) := by
  obtain ⟨ho,_,_,_⟩ := Equator.Rigid.Special.Interior.records hν S.raw S.probe S.cluster
  have hc := template_clean S.templates i j
  have hd := clean_mono (inner_mono (show unit ≤ 1 by unfold unit; norm_num)) hc
  have h₁ := even_low s ho 1 (S.stress.neutral i j) hd (S.templates.low i j)
  have h₂ := even_low s ho 0 (S.stress.neutral i j) (even_clean 1 hd) h₁
  have hz := S.zero_response hx η (Submodule.sub_mem _ (balanced_clean hc) hc) (by
    rw [map_sub,map_sub,S.templates.low]
    exact sub_eq_zero.mpr h₂)
  have ht := hz.add (S.entry_limit η hx i j)
  simpa only [scaled,map_sub,smul_sub,sub_mul,sub_add_cancel,zero_add] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
