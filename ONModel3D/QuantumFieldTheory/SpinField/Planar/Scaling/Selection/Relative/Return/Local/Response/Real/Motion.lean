module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity

/-! The moment at fixed aperture is continuous in the centers. Strong
continuity in a single slot suffices by the uniform moment bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Plane.Vertex (offPole Punctured invertObservation within_good good_within)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen fixedEigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Classical RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ} (u : Radial.System Q Δ)

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "obs" => raw u.regular.products

open Annulus.Symmetry.Physical.Translation (shift)

variable (h : Vertex.Joint Q) {R : Spacing}

theorem insertion_tendsto (z : space Q Δ) {y : ℕ → Point 2} {x : Point 2}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => Vertex.insertion u h z (y n) R) atTop (𝓝 (Vertex.insertion u h z x R)) := by
  have ht := hy.sub_const x
  rw [sub_self] at ht
  refine (strong_move u ht (Vertex.insertion u h z x R)).congr fun n => ?_
  change shift u (y n-x) (Vertex.insertion u h z x R) = _
  rw [Vertex.shift_insertion,add_sub_cancel]

private theorem pair_limit {X : Radial.Ambient Q} {Y H : ℕ → Radial.Ambient Q}
    (hy : Tendsto Y atTop (𝓝 X)) {C : ℝ} (hc : ∀ n, ‖H n‖ ≤ C) :
    Tendsto (fun n => ⟪X,H n⟫-⟪Y n,H n⟫) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := X)).sub hy).norm.mul_const C
  rw [sub_self,norm_zero,zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht)
  rw [Real.norm_eq_abs,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _))

theorem moment_tendsto {z : Fin q → space Q Δ} (hz : ∀ i, Eigen G Δ 3 (z i))
    {y : ℕ → Fin q → Point 2} {x : Fin q → Point 2}
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) (R : Spacing) :
    Tendsto (fun n => insertionMoment u h z (y n) R) atTop (𝓝 (insertionMoment u h z x R)) := by
  let U (i : Fin q) (_ : ℕ) := Vertex.insertion u h (z i) (x i) R
  let V (i : Fin q) (n : ℕ) := Vertex.insertion u h (z i) (y n i) R
  let L (F : Fin q → ℕ → Radial.Ambient Q) (n : ℕ) := fieldIntegral (fun i => F i n)
  refine replace_limit L U V tendsto_const_nhds fun J i hi => ?_
  let F := J.piecewise V U
  let W := (insert i J).piecewise V U
  have hm (j) : UniformMoment Q (fun n => ⇑(F j n)) := by
    by_cases hj : j ∈ J
    · rw [show F j = V j from piecewise_eq_of_mem J V U hj]
      exact uniform_insertion u h (hz j) (fun n => y n j) (R := R) (r := fun _ => R) (fun _ => le_rfl)
    rw [show F j = U j from piecewise_eq_of_notMem J V U hj]
    exact uniform_insertion u h (hz j) (fun _ => x j) (R := R) (r := fun _ => R) (fun _ => le_rfl)
  obtain ⟨C,Y,hY⟩ := (UniformMoment.product (univ.erase i)
    (fun j n => ⇑(F j n)) (fun j _ => hm j)).ambient
  have ht := pair_limit (H := Y) (insertion_tendsto u h (R := R) (z i) (hy i)) (fun n => (hY n).2)
  refine ht.congr fun n => ?_
  have hW : ⇑(Y n) =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, W j n ω) := by
    refine (hY n).1.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
    rw [show W j = F j from piecewise_insert_of_ne J V U (mem_erase.mp hj).1]
  change _ = fieldIntegral (fun j => F j n) - fieldIntegral (fun j => W j n)
  rw [field_pair _ i (Y n) (hY n).1,field_pair _ i (Y n) hW,
    show F i = U i from piecewise_eq_of_notMem _ _ _ hi,show W i = V i from piecewise_insert_self ..]

theorem moment_shrink {z : Fin q → space Q Δ} (hz : ∀ i, Eigen G Δ 3 (z i))
    {x : Fin q → Point 2} (hd : ∀ i j, i ≠ j → R.val+R.val ≤ radius (x i - x j))
    {r : Spacing} (hr : r.val ≤ R.val) :
    insertionMoment u h z x r = insertionMoment u h z x R := by
  let U (i : Fin q) := Vertex.insertion u h (z i) (x i) r
  let V (i : Fin q) := Vertex.insertion u h (z i) (x i) R
  have aux (J : Finset (Fin q)) : fieldIntegral (J.piecewise V U) = fieldIntegral U := by
    induction J using Finset.induction_on with
    | empty => rw [piecewise_empty]
    | @insert i J hi ih =>
      let F := J.piecewise V U
      let W := (insert i J).piecewise V U
      have hm (j) : UniformMoment Q (fun _ => ⇑(F j)) ∧ F j ∈ Radial.interior Q (x j) R := by
        by_cases hj : j ∈ J
        · rw [show F j = V j from piecewise_eq_of_mem J V U hj]
          exact ⟨uniform_insertion u h (hz j) (fun _ => x j) (R := R) (r := fun _ => R)
            (fun _ => le_rfl),Vertex.insertion_inside u h _ _ _⟩
        rw [show F j = U j from piecewise_eq_of_notMem J V U hj]
        exact ⟨uniform_insertion u h (hz j) (fun _ => x j) (R := r) (r := fun _ => r)
          (fun _ => le_rfl),Shear.Net.Law.localSpace_mono _ _ hr (Vertex.insertion_inside u h _ _ _)⟩
      obtain ⟨_,Y,hY⟩ := (UniformMoment.product (univ.erase i)
        (fun j _ => ⇑(F j)) (fun j _ => (hm j).1)).ambient
      have hW : ⇑(Y 0) =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, W j ω) := by
        refine (hY 0).1.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
        rw [show W j = F j from piecewise_insert_of_ne J V U (mem_erase.mp hj).1]
      have hremote : Y 0 ∈ Radial.exterior u (x i) R := by
        refine (remote_mem u _ _ _).mpr (field_record F (fun j hj => ?_) (hY 0).1)
        exact (remote_mem u _ _ _).mp (chamber_remote u (hd i j (mem_erase.mp hj).1.symm) (hm j).2)
      refine Eq.trans ?_ ih
      rw [field_pair W i (Y 0) hW,field_pair F i (Y 0) (hY 0).1,
        show W i = V i from piecewise_insert_self ..,show F i = U i from piecewise_eq_of_notMem _ _ _ hi]
      exact (Vertex.insertion_pair u h (hz i) hr hremote).symm
  simpa only [piecewise_univ] using! (aux univ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
