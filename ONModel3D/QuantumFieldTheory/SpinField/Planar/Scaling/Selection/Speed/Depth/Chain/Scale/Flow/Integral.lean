module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Exact

/-! A physical box probability is the spin average of the word
formed by the iterated conditional rows. The same identity holds
for the derivative, with all spins kept in the original measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical Filter MeasureTheory Reference
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter
open Gain.Private (differential differential_deriv)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {m N : ℕ}

private theorem word_push (σ : Ω) (K : Site → Word A m → Law A) (P : Site → Law A) (v : Word A N) :
    word (Tree.push K P) v = ∑ w, word P w * (Tree.transition K w).mass v := by
  let Q : Sensor A 0 0 := ⟨fun _ => P,fun _ _ => measurable_const,
    fun _ _ _ _ _ => rfl⟩
  exact Meet.Restart.one_weight (T := K) Q σ v

variable {ν : ProbabilityMeasure Ω}

theorem integral_deriv (K : Site → Word A m → Law A)
    {P : ℝ → Ω → Site → Law A} {V : ℝ → Ω → Site → A → ℝ} {t : ℝ}
    (h : ∀ᶠ r in 𝓝 t, ∀ σ i a,
      ContinuousAt (fun y : ℝ × Ω => (P y.1 y.2 i).mass a) (r,σ) ∧
      ContinuousAt (fun y : ℝ × Ω => V y.1 y.2 i a) (r,σ) ∧
      HasDerivAt (fun s => (P s σ i).mass a) (V r σ i a) r)
    (n : ℕ) (v : Word A N) :
    HasDerivAt (fun s => ∫ σ, word ((Tree.push K)^[n] (P s σ)) v ∂ν.toMeasure)
      (∫ σ, slope ((Tree.push K)^[n] (P t σ)) (drive K (P t σ) (V t σ) n) v ∂ν.toMeasure) t := by
  apply Seed.local_derivative (B := fun s σ =>
    slope ((Tree.push K)^[n] (P s σ)) (drive K (P s σ) (V s σ) n) v)
  filter_upwards [h] with r hr
  constructor
  · unfold word
    refine continuous_finsetProd _ fun i _ => continuous_iff_continuousAt.mpr fun σ => ?_
    have hP := push_continuous K (P := Function.uncurry P)
      (x := (r,σ)) (fun j a => (hr σ j a).1) n i.val (v i)
    exact hP.comp (show Continuous (fun τ : Ω => (r,τ)) from
      continuous_const.prodMk continuous_id).continuousAt
  intro σ
  exact ⟨slope_continuous K (P := Function.uncurry P) (V := Function.uncurry V)
    (x := (r,σ)) (fun i a => (hr σ i a).1) (fun i a => (hr σ i a).2.1) n v,
    slope_deriv K (P := fun s => P s σ) (fun i a => (hr σ i a).2.2) n v⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {P : Ω → Site → Law A} {Y : Letters A}

theorem integral_entries (hk : Meet.Mixing.Interior K)
    (hp : ∀ i a, Continuous fun σ => (P σ i).mass a)
    (hY : ∀ M (u : Word A M), entries Y (box M) u =
      ∫ σ, word (P σ) u ∂ν.toMeasure)
    (n : ℕ) (v : Word A N) :
    entries (K.push^[n] Y) (box N) v =
      ∫ σ, word ((Tree.push (Meet.Terminal.rule hk))^[n] (P σ)) v ∂ν.toMeasure := by
  induction n generalizing N with
  | zero => exact hY _ _
  | succ n ih =>
    let T := Meet.Terminal.rule hk
    have ht (w : Word A (Tree.combine N m)) :
        Integrable (fun σ => word ((Tree.push T)^[n] (P σ)) w) ν.toMeasure := by
      have h (i : Site) (a : A) : Continuous fun σ => ((Tree.push T)^[n] (P σ) i).mass a :=
        continuous_iff_continuousAt.mpr fun σ =>
          push_continuous T (P := P) (fun j b => (hp j b).continuousAt) n i a
      exact (continuous_finsetProd _ fun i _ => h i.val (w i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [Function.iterate_succ_apply',Meet.Restart.push hk,ih]
    have he : (fun σ => word (Tree.push T ((Tree.push T)^[n] (P σ))) v) =
        (fun σ => ∑ w, word ((Tree.push T)^[n] (P σ)) w * (Tree.transition T w).mass v) :=
      funext fun σ => word_push σ T _ v
    rw [he]
    rw [integral_finsetSum _ fun w _ => (ht w).mul_const ((Tree.transition T w).mass v)]
    simp only [integral_mul_const,T]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
