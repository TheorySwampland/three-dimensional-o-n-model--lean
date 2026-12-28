module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Packed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Limit

/-! Separation of the endpoint configurations for arbitrary moving
positive widths. Only centers and spectators belonging to distinct
original slots need distinct limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Insertion.Radial (dir dir_ne)

variable {k m : ℕ} {x : Point 2} {u : ℕ → Point 2} {t : ℕ → ℝ}
    {y : Config 2 m} {v : ℕ → Config 2 m}

theorem pair_limit (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝[>] 0)) (i : Insertion.Radial.Index) :
    Tendsto (fun j => pair (t j) (u j, v j) i) atTop
      (𝓝 (Fin.cons x (Fin.cons x y) : Config 2 (m+2))) := by
  have hw := (ht.mono_right nhdsWithin_le_nhds).smul_const (dir i)
  rw [zero_smul] at hw
  refine tendsto_pi_nhds.mpr fun a => ?_
  cases a using Fin.cases with
  | zero => simpa only [pair, Fin.cons_zero, add_zero] using hu.add hw
  | succ a =>
    cases a using Fin.cases with
    | zero => simpa only [pair, Fin.cons_succ, Fin.cons_zero, sub_zero] using hu.sub hw
    | succ a => simpa only [pair, Fin.cons_succ] using tendsto_pi_nhds.mp hv a

theorem pair_clear (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝[>] 0)) (hxy : ∀ i, x ≠ y i)
    (hi : ∀ᶠ j in atTop, Function.Injective (v j)) (i : Insertion.Radial.Index) :
    ∀ᶠ j in atTop, Function.Injective (pair (t j) (u j, v j) i) := by
  have hw := (ht.mono_right nhdsWithin_le_nhds).smul_const (dir i)
  rw [zero_smul] at hw
  have h₁ := hu.add hw
  have h₂ := hu.sub hw
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  have he : ∀ᶠ j in atTop, ∀ k, (u j + t j • dir i ≠ v j k ∧
      u j - t j • dir i ≠ v j k) := by
    refine eventually_all.mpr fun k => ?_
    have h₃ := tendsto_pi_nhds.mp hv k
    exact ((h₁.prodMk_nhds h₃).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hxy k))).and
      ((h₂.prodMk_nhds h₃).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hxy k)))
  filter_upwards [he,hi,ht.eventually self_mem_nhdsWithin] with j hj hk ht'
  have hn := smul_ne_zero (show 0 < t j from ht').ne' (dir_ne i)
  rw [pair, Fin.cons_injective_iff, Fin.cons_injective_iff]
  refine ⟨?_, fun ⟨k,hk⟩ => (hj k).2 hk.symm, hk⟩
  rintro ⟨k,hk⟩
  cases k using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, sub_eq_add_neg] at hk
    exact hn (neg_eq_self.mp (add_left_cancel hk))
  | succ k => exact (hj k).1 hk.symm

variable {X : Config 2 k} {U : ℕ → Config 2 k} {w : ℕ → Fin k → ℝ}

theorem clear (hu : Tendsto U atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 y))
    (hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝[>] 0))
    (hx : Function.Injective X) (hxy : ∀ i j, X i ≠ y j)
    (hi : ∀ᶠ j in atTop, Function.Injective (v j)) :
    ∀ᶠ j in atTop, Clear (U j) (w j) (v j) := by
  induction k generalizing m with
  | zero => exact hi
  | succ k ih =>
    have hu' : Tendsto (fun j => Fin.tail (U j)) atTop (𝓝 (Fin.tail X : Config 2 k)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hu i.succ
    have hx' : Function.Injective (Fin.tail X : Config 2 k) :=
      fun _ _ he => Fin.succ_injective _ (hx he)
    simp only [Clear]
    refine eventually_all.mpr fun i => ?_
    have hp := tendsto_pi_nhds.mp hu 0
    refine ih (w := fun j => Fin.tail (w j)) hu' (pair_limit hp hv (hw 0) i)
      (fun r => hw r.succ) hx' ?_ (pair_clear hp hv (hw 0) (hxy 0) hi i)
    intro r b
    cases b using Fin.cases with
    | zero => exact fun e => Fin.succ_ne_zero r (hx e)
    | succ b =>
      cases b using Fin.cases with
      | zero => exact fun e => Fin.succ_ne_zero r (hx e)
      | succ b => exact hxy _ _

theorem clear_packed {v : ℕ → Config 2 (k+m)} {y : Config 2 (k+m)}
    (hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝[>] 0))
    (hy : Function.Injective y) (hv : Tendsto v atTop (𝓝 y)) :
    ∀ᶠ j in atTop, Clear (v j ∘ Fin.castAdd m) (w j) (v j ∘ Fin.natAdd k) := by
  have h₁ : Tendsto (fun j => v j ∘ Fin.castAdd m) atTop (𝓝 (y ∘ Fin.castAdd m)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hv _
  have h₂ : Tendsto (fun j => v j ∘ Fin.natAdd k) atTop (𝓝 (y ∘ Fin.natAdd k)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hv _
  have hg := hv.eventually ((Fixed.Construction.isOpen_injective_config _).mem_nhds hy)
  refine clear h₁ h₂ hw (hy.comp (fun _ _ e => Fin.ext (congrArg (@Fin.val (k+m)) e))) ?_ ?_
  · intro i j he
    have e : Fin.castAdd m i = Fin.natAdd k j := hy he
    have he' := congrArg Fin.val e
    simp only [Fin.val_castAdd,Fin.val_natAdd] at he'
    omega
  exact hg.mono fun _ hj => Function.Injective.comp hj (Fin.natAdd_injective m k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
