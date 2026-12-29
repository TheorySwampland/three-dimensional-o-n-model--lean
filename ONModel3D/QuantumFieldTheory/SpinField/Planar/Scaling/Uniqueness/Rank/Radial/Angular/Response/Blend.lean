module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Basic.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join

/-! Two outer tables multiply an alternating incoming reading. The
two choices in each cosine product remain separate through the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Critical.Interaction
open Thermal.Dose.Leg (Magnetic)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Angular.Lattice (Probe Angle DoubleAngle)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {n m : ℕ}
    {ι : Type*} {l : Filter ι} {A : Data ι} {x : Magnetic K Δ}
    {D : Set (Point 2)}

def cut (b : Angle) : DoubleAngle :=
  (Real.sqrt 2)⁻¹ • (Lattice.tensor 1 b - Lattice.tensor b 1)

theorem square_cut (ξ : Probe) (a : Sheet) :
    Thermal.Dose.Neutral.Replica.Square (-(cut (ξ.mode a.q a.z))) := by
  have hm := Lattice.sheet_mass_pos (0:ℝ) a
  have he : a.mass 0 • (-Lattice.base 0 a ξ) = -(cut (ξ.mode a.q a.z)) := by
    rw [Lattice.base,cut,smul_neg,smul_smul,mul_left_comm,mul_inv_cancel₀ hm.ne',mul_one]
    rfl
  rw [← he]
  exact Lattice.square_scale (Lattice.square_base (0:ℝ) a ξ) hm.le

/-- The two radial signs from multiplying one outer and one inner cosine. -/
def blended (K : Kernel 2) (Δ : ℝ) (p : Fin n → Bool) (q : Fin m → Bool)
    (u : Config 2 (n+m)) : Magnetic K Δ :=
  (1/2:ℝ) • (point K Δ (Fin.append p q) u + point K Δ (Fin.append p fun j => !(q j)) u)

def alternate (K : Kernel 2) (Δ : ℝ) (p p' : Fin n → Bool) (q : Fin m → Bool)
    (u : Config 2 n) (z : Config 2 m) : Double.Space (Magnetic K Δ) :=
  (Real.sqrt 2)⁻¹ •
    (Double.simple (point K Δ p u) (blended K Δ p' q (Fin.append u z)) -
     Double.simple (blended K Δ p q (Fin.append u z)) (point K Δ p' u))

theorem Source.alternate_report [l.NeBot] (h : Source l A x) (hD : IsCompact D)
    (hU : ∀ z ∈ D, z ≠ 0 ∧ QFTInfra.Foundation.radius z < 1)
    (p p' : Fin n → Bool) (q : Fin m → Bool)
    {w : Config 2 (n+m) → ℝ} (hw : Measurable w)
    (hc : ContinuousOn w (safe (interior D) (n+m)))
    {M : ℝ} (hb : ∀ z, |w z| ≤ M)
    (hs : ∀ z, (∃ j, z j ∉ interior D) → w z = 0) :
    Report l volume
      (fun i uz =>
        let u := fun j => uz (Fin.castAdd m j)
        let z := fun j => uz (Fin.natAdd n j)
        let ξ := A.probe i
        w uz * A.pair i (Lattice.tensor (ξ.mode p u) (ξ.mode p' u) * cut (ξ.mode q z)))
      (fun uz => w uz * ⟪Double.wedge (vacuum K Δ) x,
        alternate K Δ p p' q (fun j => uz (Fin.castAdd m j)) (fun j => uz (Fin.natAdd n j))⟫_ℝ) := by
  have hP := (h.reading hD hU p).prolong m
  have hP' := (h.reading hD hU p').prolong m
  have h₁ := hP.pair_volume h (h.reading hD hU (Fin.append p' q)) hw hc hb hs
  have h₂ := hP.pair_volume h (h.reading hD hU (Fin.append p' fun j => !(q j))) hw hc hb hs
  have h₃ := (h.reading hD hU (Fin.append p q)).pair_volume h hP' hw hc hb hs
  have h₄ := (h.reading hD hU (Fin.append p fun j => !(q j))).pair_volume h hP' hw hc hb hs
  apply (((h₁.add h₂).sub (h₃.add h₄)).mul ((Real.sqrt 2)⁻¹ * (1/2:ℝ))).congr
  · intro i uz
    let u : Config 2 n := fun j => uz (Fin.castAdd m j)
    let z : Config 2 m := fun j => uz (Fin.natAdd n j)
    have he : Fin.append u z = uz := by
      funext j
      cases j using Fin.addCases <;> simp [u,z]
    change _ = w uz * A.pair i
      (Lattice.tensor ((A.probe i).mode p u) ((A.probe i).mode p' u) * cut ((A.probe i).mode q z))
    simp only [cut,mul_smul_comm,mul_sub,Lattice.tensor_mul,mul_one]
    rw [
      Lattice.Probe.times _ p' q,Lattice.Probe.times _ p q,he]
    have hr (a b c : Angle) : Lattice.tensor a ((1/2:ℝ) • (b+c)) =
        (1/2:ℝ) • (Lattice.tensor a b + Lattice.tensor a c) := by
      ext v
      simp only [Lattice.tensor_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
      ring
    have hl (a b c : Angle) : Lattice.tensor ((1/2:ℝ) • (a+b)) c =
        (1/2:ℝ) • (Lattice.tensor a c + Lattice.tensor b c) := by
      ext v
      simp only [Lattice.tensor_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
      ring
    simp only [hr,hl,map_smul,map_sub,map_add,smul_eq_mul]
    ring
  · intro uz
    let u : Config 2 n := fun j => uz (Fin.castAdd m j)
    let z : Config 2 m := fun j => uz (Fin.natAdd n j)
    have he : Fin.append u z = uz := by
      funext j
      cases j using Fin.addCases <;> simp [u,z]
    change _ = w uz * ⟪Double.wedge (vacuum K Δ) x,alternate K Δ p p' q u z⟫_ℝ
    simp only [alternate,blended,he,Double.simple,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,TensorProduct.add_tmul,TensorProduct.tmul_add,
      UniformSpace.Completion.coe_smul,UniformSpace.Completion.coe_add,real_inner_smul_right,
      inner_sub_right,inner_add_right]
    ring

theorem Report.append {F : ι → Config 2 (n+m) → ℝ} {f : Config 2 (n+m) → ℝ}
    (h : Report l volume F f) :
    Report l (volume : Measure (Config 2 n × Config 2 m))
      (fun i uz => F i (Fin.append uz.1 uz.2)) (fun uz => f (Fin.append uz.1 uz.2)) := by
  let v (u : Config 2 n × Config 2 m) : Config 2 (n+m) := Fin.append u.1 u.2
  have hv : MeasurePreserving v volume volume := Stress.Shear.Net.Window.append_volume
  have he : MeasurableEmbedding v := hv.measurable.measurableEmbedding fun u z h => by
    apply Prod.ext
    · funext j
      simpa only [v,Fin.append_left] using congrFun h (Fin.castAdd m j)
    · funext j
      simpa only [v,Fin.append_right] using congrFun h (Fin.natAdd n j)
  exact ⟨(hv.integrable_comp_emb he).mpr h.integrable,
    h.eventual.mono fun _ hi => (hv.integrable_comp_emb he).mpr hi,
    by simpa only [← hv.integral_comp he] using h.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
