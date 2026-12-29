module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! The lattice axis is the unit physical axis. The physical distant
insertion pairing therefore has the unit orthonormal coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Filter Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis)
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Packet.Field.Plane
open Stress.Insertion.Radial (axisTime radius_axisTime)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology RealInnerProductSpace

def axisSite : Site := Pi.single 0 1

theorem embed_axis (n : ℕ) :
    embed (n • axisSite) = (n:ℝ) • axisTime := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [embed,axisSite,axisTime,axis]
  · simp [embed,axisSite,axisTime,axis,hi]

theorem norm_axis (n : ℕ) : ‖n • axisSite‖ = (n:ℝ) := by
  have he : n • axisSite = Pi.single 0 (n:ℤ) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [axisSite]
    · simp [axisSite,hi]
  rw [he,Pi.norm_single]
  simp

theorem radius_axis (n : ℕ) : radius (embed (n • axisSite)) = (n:ℝ) := by
  rw [embed_axis,Geometry.radius_smul (Nat.cast_nonneg _),radius_axisTime,mul_one]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

theorem insertion_read (h : Vertex.Joint Q) (x : Point 2) (R : Spacing)
    (z : Uniqueness.Rank.Radial.Wall.Read.space Q Δ) :
    Radial.inward v.system x R
      ⟨Vertex.insertion v.system h z x R,Vertex.insertion_inside v.system h z x R⟩ =
      (R.val^3)⁻¹ • z := by
  let Z : Radial.interior Q x R := ⟨_,Vertex.chart_inside v.system x R h z⟩
  change Radial.inward v.system x R ((R.val^3)⁻¹ • Z) = _
  rw [map_smul,Vertex.chart_inward]

theorem insertion_limit (s : Setup v r) (h : Vertex.Joint Q) (i j : Fin r) :
    Tendsto (fun n : ℕ => ((width m:ℝ)^n)^6 *
      ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
        Vertex.insertion v.system h (s.vector j) (embed (((width m)^n) • axisSite)) Vertex.unit⟫)
      atTop (𝓝 (if i = j then 1 else 0)) := by
  let x (n : ℕ) := embed (((width m)^n) • axisSite)
  let U : Radial.interior Q 0 Vertex.unit :=
    ⟨_,Vertex.insertion_inside v.system h (s.vector i) 0 Vertex.unit⟩
  have hx : Tendsto x atTop (comap radius atTop) := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def,x,radius_axis,Nat.cast_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans v.wide)
  have hlim := (Vertex.distant_read v.system h v.orthogonal (s.mode j) (s.primary j)
    U.property).comp hx
  have hread : Vertex.response v.system h (s.vector j) Vertex.unit U.val =
      if i = j then 1 else 0 := by
    rw [Vertex.response_local,show Radial.inward v.system 0 Vertex.unit U =
      (Vertex.unit.val^3)⁻¹ • s.vector i from insertion_read (v := v) h 0 Vertex.unit (s.vector i)]
    simp only [Vertex.unit,one_pow,inv_one,one_smul,one_mul]
    rw [real_inner_comm,orthonormal_iff_ite.mp s.orthonormal]
  rw [hread] at hlim
  exact hlim.congr fun n => by
    change radius (x n)^6 * ⟪Vertex.insertion v.system h (s.vector j) (x n) Vertex.unit,
      U.val⟫ = _
    simp only [x,radius_axis,Nat.cast_pow,U,real_inner_comm _ (Vertex.insertion _ _ _ 0 _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
