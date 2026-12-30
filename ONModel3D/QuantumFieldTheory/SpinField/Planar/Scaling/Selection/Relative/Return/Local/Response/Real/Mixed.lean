module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Aperture

/-! Replace every calibrated letter field by a radial insertion on a
disjoint sphere. The exterior probe is the product of the other slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (Eigen flow UnitRadius)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "b" => (width m:ℝ)

open Recovery.Strong.Magnetic (info)

variable {z : Fin q → space Q Δ} (u : ∀ i, CubicTest v T (z i))
    (h : Vertex.Joint Q)
    (x : ℕ → Fin q → Point 2) (R : Spacing)

theorem replace_physical (hz : ∀ i, Eigen G Δ 3 (z i)) {k : ℕ} (hT : (k:ℝ) < T)
    (hd : ∀ n i j, i ≠ j → (Dilation.mesh (magnification m n) R).val +
      (Dilation.mesh (magnification m n) R).val ≤ QFTInfra.Foundation.radius (x n i-x n j))
    {l : ℝ} (hl : Tendsto (fun n => (b^n)^k *
      fieldIntegral (fun i => ((u i).field (x n i)).val)) atTop (𝓝 l)) :
    Tendsto (fun n => (b^n)^k * insertionMoment v.system h z (x n)
      (Dilation.mesh (magnification m n) R)) atTop (𝓝 l) := by
  let D (n : ℕ) := Dilation.mesh (magnification m n) R
  let U (i : Fin q) (n : ℕ) := ((u i).field (x n i)).val
  let V (i : Fin q) (n : ℕ) := Vertex.insertion v.system h (z i) (x n i) (D n)
  let L (F : Fin q → ℕ → Radial.Ambient Q) (n : ℕ) :=
    (b^n)^k * fieldIntegral (fun i => F i n)
  have hb : 1 < b := one_lt_two.trans v.wide
  have hr (n) : R.val ≤ (D n).val := le_mul_of_one_le_left R.property.le (one_le_pow₀ hb.le)
  refine replace_limit L U V hl fun J i hi => ?_
  let F := J.piecewise V U
  let W := (insert i J).piecewise V U
  have hF (j) : F j = V j ∨ F j = U j := by
    by_cases hj : j ∈ J
    · exact .inl (piecewise_eq_of_mem J V U hj)
    exact .inr (piecewise_eq_of_notMem J V U hj)
  have hm (j) : UniformMoment Q (fun n => ⇑(F j n)) := by
    rcases hF j with hj|hj
    · rw [hj]
      exact uniform_insertion v.system h (hz j) (fun n => x n j) hr
    rw [hj]
    exact (u j).uniform (fun n => x n j)
  have hs : ∀ᶠ n in atTop, ∀ j, F j n ∈ Radial.interior Q (x n j) (D n) := by
    refine eventually_all.mpr fun j => ?_
    rcases hF j with hj|hj
    · rw [hj]
      exact .of_forall fun n => Vertex.insertion_inside v.system h _ _ _
    rw [hj]
    filter_upwards [magnification_fits hb R (Model.ball (u j).n)] with n hn
    exact Shear.Net.Law.localSpace_mono _ _ hn ((u j).field (x n j)).property
  obtain ⟨C,Y,hY⟩ := (UniformMoment.product (univ.erase i)
    (fun j n => ⇑(F j n)) (fun j _ => hm j)).ambient
  have hremote : ∀ᶠ n in atTop, Y n ∈ Radial.exterior v.system (x n i) (D n) := by
    filter_upwards [hs] with n hn
    refine (remote_mem v.system _ _ _).mpr
      (field_record (fun j => F j n) (fun j hj => ?_) (hY n).1)
    exact (remote_mem v.system _ _ _).mp
      (chamber_remote v.system (hd n i j (mem_erase.mp hj).1.symm) (hn j))
  have h₁ := (u i).probe_limit h (hz i) hT (fun n => x n i) R Y (fun n => (hY n).2) hremote
  refine h₁.congr fun n => ?_
  have hW : ⇑(Y n) =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, W j n ω) := by
    refine (hY n).1.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
    rw [show W j = F j from piecewise_insert_of_ne J V U (mem_erase.mp hj).1]
  change _ = (b^n)^k * fieldIntegral (fun j => F j n) -
    (b^n)^k * fieldIntegral (fun j => W j n)
  rw [field_pair _ i (Y n) (hY n).1,field_pair _ i (Y n) hW,
    show F i = U i from piecewise_eq_of_notMem _ _ _ hi,
    show W i = V i from piecewise_insert_self ..,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
