module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Local

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Bound

/-! After fixing the previous grade, the next observation depends only
on the true center. No extra price is needed for its private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Finset StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
open Recovery.Layer.Band (domain)
open Tier (mix)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {ν : ProbabilityMeasure Ω}

variable [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {p : Reference.Letters (F × C)}
    {Z : Word (F × C) N × Ω → ℝ} {B : ℝ}

open Shield.Raw (Reading)
open Shield.Frontier (Bounded Reads)
variable {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y]
variable {r k : (Word (F × C) N × Ω) × U → Y} {V : Reading Y} {E : Kernel (Word (F × C) N × Ω) U} [IsMarkovKernel E]
    {D : Kernel ((Word (F × C) N × Ω) × U) Y} [IsMarkovKernel D]

def Reveals (L : ℕ) (i : Site) (k : (Word (F × C) N × Ω) × U → Y) (D : Kernel ((Word (F × C) N × Ω) × U) Y) :=
  ∀ x y, k x = k y → (∀ j ∈ tile 0 L i, x.1.2 j = y.1.2 j) → D x = D y

theorem output (hk : Outside L T k) (hd : Reveals L i k D)
    (hi : i ∈ T) (x : (Word (F × C) N × Ω) × U) {f : Y → ℝ} (hf : Check f 1) :
    ∃ g : Ω → ℝ, Check g 1 ∧ DependsOn g (tile 0 L i : Set Site) ∧
      ∀ y, k x = k y → (∫ z, f z ∂(D ∘ₖ update P Q S N T U) y) =
        ∫ τ, g τ ∂(resample (mix P Q S) y.1.1 T y.1.2).toMeasure := by
  let F (q : Word (F × C) N × Ω) := ∫ z, f z ∂D (q,x.2)
  let g (τ : Ω) := F (Hit.patch L i x.1 τ)
  have hm := hf.averaged D
  refine ⟨g,(hm.comp measurable_prodMk_right).comp (Hit.measurable_patch L i x.1),
    Hit.local_patch L i x.1 F,?_⟩
  intro y hy
  have hv : Measurable (fun τ : Ω => ((y.1.1,τ),y.2)) :=
    measurable_prodMk_left.prodMk measurable_const
  rw [Kernel.integral_comp (hf.integrable _),applied,integral_map hv.aemeasurable
    hm.1.aestronglyMeasurable]
  refine integral_congr_ae (resample_fixed.mono fun τ hτ => ?_)
  have hx : k (Hit.patch L i x.1 τ,x.2) = k x := by
    refine hk x _ fun j hj => ite_eq_right ?_
    exact fun h => hj ((Finset.mem_singleton.mp h).symm ▸ hi)
  have he := hd ((y.1.1,τ),y.2) (Hit.patch L i x.1 τ,x.2)
    ((hk y τ hτ).trans (hy.symm.trans hx.symm))
    (fun _ hj => (ite_eq_left (Finset.mem_singleton.mpr (Block.mem_tile.mp hj))).symm)
  exact congrArg (fun m : Measure Y => ∫ z, f z ∂m) he

theorem cost (hk : Outside L T k) (hd : Reveals L i k D) (hi : i ∈ T)
    (ha : ∀ x y, k x = k y → Active S i t x.1.1 y.1.1)
    (hc : Compares P Q S t i T Z) (V : Reading Y) :
    Cost k V (D ∘ₖ update P Q S N T U) (Z ∘ Prod.fst) := by
  intro x y h f hf _
  have ht : Check f 1 := ⟨hf.measurable,fun z => by
    rw [abs_of_nonneg (hf.lower z)]; exact hf.upper z⟩
  obtain ⟨g,hg,hv,he⟩ := output (P := P) (Q := Q) (S := S) hk hd hi x ht
  rw [he x rfl,he y h]
  exact hc _ _ (ha x y h) g hg hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
