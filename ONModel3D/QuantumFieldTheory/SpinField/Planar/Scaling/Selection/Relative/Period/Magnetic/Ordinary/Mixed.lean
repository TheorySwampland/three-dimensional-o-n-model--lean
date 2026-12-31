module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Aperture

/-! Transfer the finite table limit to a simultaneous insertion
at every label, with the other slots as exterior probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Selection.Return.Local
open Smooth (Label totalEnergy)
open Response (magnification magnification_fits chamber_remote fieldIntegral field_pair
  field_record replace_limit UniformMoment fieldIntegral_smul fieldIntegral_place)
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


theorem scale_insertion (w : Radial.System Q Δ) (h : Vertex.Joint Q) (d : ℝ)
    (z : space Q Δ) (a R : Spacing) (x : Point 2) :
    Vertex.place w 0 a (insertion w h d z x R) =
      a.val^d • insertion w h d z (a.val • x) (Dilation.mesh a R) := by
  rw [insertion,insertion,map_smul]
  change (R.val^d)⁻¹ • Vertex.place w 0 a (Vertex.place w x R (Vertex.realize w h z)) =
    a.val^d • (((a.val*R.val)^d)⁻¹ • Vertex.place w (a.val • x)
      (Dilation.mesh a R) (Vertex.realize w h z))
  rw [Vertex.scale_place,Real.mul_rpow a.property.le R.property.le,mul_inv,smul_smul,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos a.property d).ne']

def moment (w : Radial.System Q Δ) (h : Vertex.Joint Q) (d : Fin q → ℝ)
    (z : Fin q → space Q Δ) (x : Fin q → Point 2) (R : Spacing) : ℝ :=
  fieldIntegral (fun i => insertion w h (d i) (z i) (x i) R)

theorem moment_scale (w : Radial.System Q Δ) (h : Vertex.Joint Q) (d : Fin q → ℝ)
    (z : Fin q → space Q Δ) (x : Fin q → Point 2) (a R : Spacing) :
    a.val^(∑ i, d i) * moment w h d z (fun i => a.val • x i) (Dilation.mesh a R) =
      moment w h d z x R := by
  have ht := fieldIntegral_place w a (fun i => insertion w h (d i) (z i) (x i) R)
  simp only [scale_insertion,fieldIntegral_smul] at ht
  rw [Real.rpow_sum_of_pos a.property]
  exact ht

variable {P : Fin q → Label s} {z : Fin q → space Q Δ}
    (u : ∀ i, Table v T (P i).energy (z i))
    (h : Vertex.Joint Q)
    (x : ℕ → Fin q → Point 2) (R : Spacing)

theorem replace_physical (hz : ∀ i, Represents (P i) (z i))
    (hd₀ : ∀ i, 0 ≤ (P i).energy) (hT : ((3*q:ℕ):ℝ) < T)
    (hd : ∀ n i j, i ≠ j → (Dilation.mesh (magnification m n) R).val +
      (Dilation.mesh (magnification m n) R).val ≤ QFTInfra.Foundation.radius (x n i-x n j))
    {l : ℝ} (hl : Tendsto (fun n => (b^totalEnergy P)^n *
      fieldIntegral (fun i => ((u i).test.field (x n i)).val)) atTop (𝓝 l)) :
    Tendsto (fun n => (b^totalEnergy P)^n * moment v.system h (fun i => (P i).energy) z (x n)
      (Dilation.mesh (magnification m n) R)) atTop (𝓝 l) := by
  let D (n : ℕ) := Dilation.mesh (magnification m n) R
  let U (i : Fin q) (n : ℕ) := ((u i).test.field (x n i)).val
  let V (i : Fin q) (n : ℕ) := insertion v.system h (P i).energy (z i) (x n i) (D n)
  let L (F : Fin q → ℕ → Radial.Ambient Q) (n : ℕ) :=
    (b^totalEnergy P)^n * fieldIntegral (fun i => F i n)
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
      exact uniform_insertion v.system h (hz j).eigen (hz j).low (hd₀ j) (fun n => x n j) hr
    rw [hj]
    exact (u j).test.uniform (fun n => x n j)
  have hs : ∀ᶠ n in atTop, ∀ j, F j n ∈ Radial.interior Q (x n j) (D n) := by
    refine eventually_all.mpr fun j => ?_
    rcases hF j with hj|hj
    · rw [hj]
      exact .of_forall fun n => insertion_inside v.system h _ _ _ _
    rw [hj]
    filter_upwards [magnification_fits hb R (Model.ball (u j).n)] with n hn
    exact Shear.Net.Law.localSpace_mono _ _ hn ((u j).test.field (x n j)).property
  obtain ⟨C,Y,hY⟩ := (UniformMoment.product (univ.erase i)
    (fun j n => ⇑(F j n)) (fun j _ => hm j)).ambient
  have hremote : ∀ᶠ n in atTop, Y n ∈ Radial.exterior v.system (x n i) (D n) := by
    filter_upwards [hs] with n hn
    refine (remote_mem v.system _ _ _).mpr
      (field_record (fun j => F j n) (fun j hj => ?_) (hY n).1)
    exact (remote_mem v.system _ _ _).mp
      (chamber_remote v.system (hd n i j (mem_erase.mp hj).1.symm) (hn j))
  have h₁ := (u i).probe_limit h (hz i).eigen hT (fun n => x n i) R Y (fun n => (hY n).2) hremote
  refine (lighter hz h₁).congr fun n => ?_
  have hW : ⇑(Y n) =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, W j n ω) := by
    refine (hY n).1.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
    rw [show W j = F j from piecewise_insert_of_ne J V U (mem_erase.mp hj).1]
  change _ = (b^totalEnergy P)^n * fieldIntegral (fun j => F j n) -
    (b^totalEnergy P)^n * fieldIntegral (fun j => W j n)
  rw [field_pair _ i (Y n) (hY n).1,field_pair _ i (Y n) hW,
    show F i = U i from piecewise_eq_of_notMem _ _ _ hi,
    show W i = V i from piecewise_insert_self ..,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
