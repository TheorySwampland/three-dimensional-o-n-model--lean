module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Point

/-! The two public averages converge with the physical root
intensity and the same conversion of the magnetic unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {ℓ : ℕ → ℝ} {a : Spacing} {c Δ M : ℝ}
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {v w : ℕ → Site} {x y : Point 2}

    {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}

theorem sample_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (he : Vanishing e) (hn : ∀ᶠ j in atTop, 4 ≤ ℓ j)
    (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = a.val)
    (hc : Tendsto (fun j => Mesh.conversion ν z (e j) (ℓ j)) atTop (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (hm : FirstZero.RegularLaw μ) (hr : Reconstructs μ N J) (hd : Scales μ Δ)
    (hv : Tendsto (fun n => position (e n) (v n)) atTop (𝓝 x))
    (hw : Tendsto (fun n => position (e n) (w n)) atTop (𝓝 y))
    (i j l m : Fin 3) :
    let X := tensor μ (Limit.window W c) H k hk M Δ a
    let V := fun n => Grid.Net.reading W ν H k (ℓ n) M
    Tendsto (fun n => (e n).val⁻¹ ^ 6 *
      ∫ σ, V n (shiftSpin (v n) σ) i j * V n (shiftSpin (w n) σ) l m ∂ν.toMeasure)
      atTop (𝓝 ⟪X x i j,X y l m⟫) := by
  intro X V
  let F n t := entry W ν H k (ℓ n) M i j t (v n)
  let G n t := entry W ν H k (ℓ n) M l m t (w n)
  let B := ((180*2)/4096 * Response.Root.netPrice W k 2)*M^24
  have hF : ∀ᶠ n in atTop, ∀ t, MemLp (F n t) 2 ν.toMeasure ∧
      lpNorm (F n t) 2 ν.toMeasure ≤ B :=
    hn.mono fun n hl' t => entry_bound hν W H hg hl' hM i j t (v n)
  have hG : ∀ᶠ n in atTop, ∀ t, MemLp (G n t) 2 ν.toMeasure ∧
      lpNorm (G n t) 2 ν.toMeasure ≤ B :=
    hn.mono fun n hl' t => entry_bound hν W H hg hl' hM l m t (w n)
  have hp := pass (F := F) (G := G) (Grid.Net.law H).toMeasure
    (fun n => measurable_entry W ν H k (ℓ n) M i j (v n))
    (fun n => measurable_entry W ν H k (ℓ n) M l m (w n)) hF hG
    (point W H k hk hν hS hl he hn hℓ hc hg hM hv hw i j l m)
  unfold X
  rw [tensor_inner (Limit.window W c) H k hk a hM hm hr hd]
  refine (hp.const_mul (Sensor.intensity k a ^ 2)).congr' ?_
  filter_upwards [hn,hℓ] with n hn' hn''
  simp only [V,entry_eq hν W H hg hn' hM,F,G]
  have heq (A C u v : ℝ) : (A * u) * (C * v) = A * C * (u * v) := by ring
  simp_rw [heq ((k:ℝ)^3 * (ℓ n)⁻¹^3) ((k:ℝ)^3 * (ℓ n)⁻¹^3),integral_const_mul]
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [Sensor.intensity,← hn'']
  rw [mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
