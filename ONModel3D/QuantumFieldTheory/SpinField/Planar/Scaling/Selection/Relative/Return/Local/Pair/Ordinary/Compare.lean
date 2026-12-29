module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Disjoint

/-! Replacement of two finite words by their cubic radial insertions on
disjoint spheres. The product bound uses their inward radial errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Meet.Reading Stress
open QFTInfra.Foundation (Point)
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Insertion.Radial (flow)
open Equator.Rigid (normalizedKernel)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

private theorem radial_difference {x y : Point 2} {R : Spacing}
    (hg : R.val + R.val < Critical.Interaction.radius (x-y))
    (F U : Radial.interior Q x R) (G V : Radial.interior Q y R) :
    |⟪F.val,G.val⟫ - ⟪U.val,V.val⟫| ≤
    ‖Radial.inward v.system x R F - Radial.inward v.system x R U‖ *
      ‖Radial.inward v.system y R G‖ +
      ‖Radial.inward v.system x R U‖ *
        ‖Radial.inward v.system y R G - Radial.inward v.system y R V‖ := by
  have he : ⟪F.val,G.val⟫ - ⟪U.val,V.val⟫ =
      ⟪(F-U).val,G.val⟫ + ⟪U.val,(G-V).val⟫ := by
    simp only [Submodule.coe_sub,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  have hx := Radial.disjoint v.system hg (F-U) G
  have hy := Radial.disjoint v.system hg U (G-V)
  rw [map_sub] at hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem radial_grow {x : Point 2} {R B : Spacing} (hb : B.val ≤ R.val)
    (F : Radial.interior Q x B) :
    let F' : Radial.interior Q x R :=
      ⟨F.val,Shear.Net.Law.localSpace_mono _ _ hb F.property⟩
    Radial.inward v.system x R F' = flow (magneticExtension (normalizedKernel Q)) Δ
      (B.val/R.val) (Radial.inward v.system x B F) := by
  let t : Spacing := ⟨B.val/R.val,div_pos B.property R.property⟩
  exact Radial.nested v.system x (t := t) (mul_div_cancel₀ _ R.property.ne').symm
    ((div_le_one R.property).mpr hb) F

theorem insertion_pair_aperture (s : Setup v r) (h : Vertex.Joint Q)
    (i j : Fin r) {x : Point 2} {R : Spacing}
    (hR : 1 ≤ R.val) (hg : R.val + R.val < Critical.Interaction.radius (0-x)) :
    ⟪Vertex.insertion v.system h (s.vector i) 0 R,Vertex.insertion v.system h (s.vector j) x R⟫ =
    ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
      Vertex.insertion v.system h (s.vector j) x Vertex.unit⟫ := by
  have h₁ := Vertex.insertion_pair v.system h (mem_eigen.mp (s.mode i).1)
    (show Vertex.unit.val ≤ R.val from hR)
    (Radial.across v.system (Radial.reverse_gap hg)
      ⟨_,Vertex.insertion_inside v.system h (s.vector j) x R⟩).property
  have hsmall : Vertex.unit.val + R.val < Critical.Interaction.radius (0-x) :=
    lt_of_le_of_lt (show Vertex.unit.val + R.val ≤ R.val + R.val by
      change 1 + R.val ≤ _
      linarith only [hR]) hg
  have h₂ := Vertex.insertion_pair v.system h (mem_eigen.mp (s.mode j).1)
    (show Vertex.unit.val ≤ R.val from hR)
    (Radial.across v.system hsmall
      ⟨_,Vertex.insertion_inside v.system h (s.vector i) 0 Vertex.unit⟩).property
  change ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
    Vertex.insertion v.system h (s.vector j) x R⟫ =
    ⟪Vertex.insertion v.system h (s.vector i) 0 R,
      Vertex.insertion v.system h (s.vector j) x R⟫ at h₁
  change ⟪Vertex.insertion v.system h (s.vector j) x Vertex.unit,
    Vertex.insertion v.system h (s.vector i) 0 Vertex.unit⟫ =
    ⟪Vertex.insertion v.system h (s.vector j) x R,
      Vertex.insertion v.system h (s.vector i) 0 Vertex.unit⟫ at h₂
  exact h₁.symm.trans ((real_inner_comm ..).trans
    (h₂.symm.trans (real_inner_comm ..)))

namespace Transport

variable {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

theorem word_error {α : ℝ} (ha : Letter.Packet.Field.Annulus.Gap v.system α)
    (h : Vertex.Joint Q) (i j : Fin r) {n : ℕ} {f g : (↥(box n) → A) → ℝ}
    {F G : LocalTest.regular v.fixed}
    (hF : F.val = (Hilbert.tests v.q).expand (box n) f)
    (hG : G.val = (Hilbert.tests v.q).expand (box n) g)
    (u : Site) (hu : (n:ℝ)+n < ‖u‖) {R : Spacing}
    (hR : 1 ≤ R.val) (hb : (Model.ball n).val ≤ R.val)
    (hg : R.val + R.val < Critical.Interaction.radius (0-embed u)) :
    let t := (Model.ball n).val/R.val
    let e := fun (k : Fin r) (X : LocalTest.regular v.fixed) =>
      t^α * (2*‖X.val‖) + (Fintype.card (ModeIndex Q Δ):ℝ) *
        ‖readings he X - readings he (p.ordinary w k)‖
    |⟪F.val,Meet.Restart.Layer.translate v.homogeneous u G.val⟫ -
      ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
        Vertex.insertion v.system h (s.vector j) (embed u) Vertex.unit⟫| ≤
      e i F * ((R.val^3)⁻¹ + e j G) + (R.val^3)⁻¹ * e j G := by
  intro t e
  let x := embed u
  obtain ⟨P,hP,hread⟩ := Plane.offset v.system (v.cylinder g) x
  let L := (v.cylinder f).vector v.system
  let L' : Radial.interior Q 0 R := ⟨L.val,Shear.Net.Law.localSpace_mono _ _ hb L.property⟩
  let P' : Radial.interior Q x R := ⟨P.val,Shear.Net.Law.localSpace_mono _ _ hb P.property⟩
  let U : Radial.interior Q 0 R := ⟨_,Vertex.insertion_inside v.system h (s.vector i) 0 R⟩
  let V : Radial.interior Q x R := ⟨_,Vertex.insertion_inside v.system h (s.vector j) x R⟩
  have hleft : ‖Radial.inward v.system 0 R L' - Radial.inward v.system 0 R U‖ ≤ e i F := by
    rw [radial_grow (v := v) hb L,insertion_read (v := v)]
    exact p.ordinary_flow w ha i hF hR hb
  have hright : ‖Radial.inward v.system x R P' - Radial.inward v.system x R V‖ ≤ e j G := by
    rw [radial_grow (v := v) hb P,hread,insertion_read (v := v)]
    exact p.ordinary_flow w ha j hG hR hb
  have hnormU : ‖Radial.inward v.system 0 R U‖ = (R.val^3)⁻¹ := by
    rw [insertion_read (v := v),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),s.orthonormal.1,mul_one]
  have hnormV : ‖Radial.inward v.system x R V‖ = (R.val^3)⁻¹ := by
    rw [insertion_read (v := v),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),s.orthonormal.1,mul_one]
  have hnormP : ‖Radial.inward v.system x R P'‖ ≤ (R.val^3)⁻¹ + e j G := by
    have ht := norm_add_le (Radial.inward v.system x R V)
        (Radial.inward v.system x R P' - Radial.inward v.system x R V)
    rw [add_sub_cancel,hnormV] at ht
    exact ht.trans (add_le_add_right hright _)
  have heq : ⟪F.val,Meet.Restart.Layer.translate v.homogeneous u G.val⟫ = ⟪L'.val,P'.val⟫ := by
    rw [hF,hG,Plane.word v f g u hu]
    exact Plane.integral_pair _ _ _ _ ((v.cylinder f).represents v.system) hP
  rw [heq,← insertion_pair_aperture s h i j hR hg]
  exact (radial_difference (v := v) hg L' U P' V).trans (add_le_add
    (mul_le_mul hleft hnormP (norm_nonneg _) ((norm_nonneg _).trans hleft))
    (by rw [hnormU]; exact mul_le_mul_of_nonneg_left hright (by positivity)))

end Transport
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
