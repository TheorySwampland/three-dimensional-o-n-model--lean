module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Step
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Separating one magnetic insertion from a word contained in the
quarter ball. A positive approximate identity in the first slot converges
in the radial norm, uniformly over its shape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Stress
open Geometry Multiple.Expansion.Window
open Insertion.Radial (Space state state_smooth)
open Insertion.Radial.Buffer (cons_good)
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}
    {z : Point 2} {g : RealTest}

def Small (f : Fin n → RealTest) : Prop :=
  ∀ i, ∀ y ∈ tsupport ⇑(f i), radius y < 1/4

def front (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (z : Point 2) : Space G Δ :=
  ∫ y : Config 2 n, (∏ i, f i (y i)) • state G Δ (Fin.cons 0 l) (Fin.cons z y)

theorem valid_front (hf : Valid f) (hs : Small f) (hg : HasCompactSupport ⇑g)
    (ha : ∀ x ∈ tsupport ⇑g, radius x ∈ Set.Ioo (1/4) 1) :
    Valid (Fin.cons g f) := by
  have hd (j) : Disjoint (tsupport ⇑g) (tsupport ⇑(f j)) :=
    Set.disjoint_left.mpr fun x hx hy => (hs j x hy).not_ge (ha x hx).1.le
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hg
    | succ j => rw [Fin.cons_succ]; exact hf.compact _
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      intro x hx
      refine ⟨?_,(ha x hx).2⟩
      intro e
      have := (ha x hx).1
      subst x
      norm_num [radius] at this
    | succ j => rw [Fin.cons_succ]; exact hf.inside _
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · rw [Fin.cons_zero,Fin.cons_succ]; exact hd _
  · rw [Fin.cons_zero,Fin.cons_succ]; exact (hd _).symm
  · rw [Fin.cons_succ,Fin.cons_succ]
    exact hf.disjoint (fun e => hij (congrArg Fin.succ e))

theorem continuous_front (hc : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hf : Valid f) (hs : Small f) (hz : radius z = 1/2) :
    ContinuousAt (front G Δ l f) z := by
  let s : Set (Point 2) := radius ⁻¹' Set.Ioo (1/4) 1
  have hmem : s ∈ 𝓝 z :=
    continuous_radius.continuousAt (isOpen_Ioo.mem_nhds (by rw [hz]; norm_num))
  let m := fun y : Config 2 n => ∏ i, f i (y i)
  have hm : Continuous m := continuous_finsetProd _ fun i _ =>
    (f i).continuous.comp (continuous_apply i)
  have hk : IsCompact (tsupport m) :=
    (isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf.compact).of_isClosed_subset
      (isClosed_tsupport _) hf.support
  refine ContinuousOn.continuousAt (continuousOn_integral_of_compact_support
    (f := fun x y => m y • state G Δ (Fin.cons 0 l) (Fin.cons x y)) hk ?_ ?_) hmem
  · rintro ⟨x,y⟩ ⟨hx,_⟩
    apply ContinuousAt.continuousWithinAt
    by_cases hy : y ∈ tsupport m
    · have hh : radius x ∈ Set.Ioo (1/4) 1 := hx
      have hn : x ≠ 0 := by
        intro e
        subst x
        norm_num [radius] at hh
      have hgood := cons_good (hf.good (hf.support hy)) hn hh.2
        (fun k => (hs k _ (hf.support hy k)).trans hh.1)
      have ht : Continuous (fun v : Point 2 × Config 2 n => (Fin.cons v.1 v.2 : Config 2 (n+1))) := by
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact continuous_fst
        | succ k =>
          simp only [Fin.cons_succ]
          exact (continuous_apply k).comp continuous_snd
      exact (hm.comp continuous_snd).continuousAt.smul
        ((state_smooth hc (Fin.cons 0 l) hgood).continuousAt.comp
          (x := (x,y)) (g := state G Δ (Fin.cons 0 l))
          (f := fun v : Point 2 × Config 2 n => (Fin.cons v.1 v.2 : Config 2 (n+1)))
            ht.continuousAt)
    · have he : ∀ᶠ v : Point 2 × Config 2 n in 𝓝 (x,y), v.2 ∉ tsupport m :=
        continuous_snd.continuousAt ((isClosed_tsupport m).isOpen_compl.mem_nhds hy)
      refine (show ContinuousAt (fun _ => (0 : Space G Δ)) (x,y) from continuousAt_const).congr
        (he.mono fun v hv => ?_)
      simp only [Function.uncurry,image_eq_zero_of_notMem_tsupport hv,zero_smul]
  · intro x y _ hy
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

theorem integrate_front (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hv : Valid (Fin.cons g f)) :
    Integrable (fun x => g x • front G Δ l f x) ∧
    window G Δ (Fin.cons 0 l) (Fin.cons g f) = ∫ x, g x • front G Δ l f x := by
  let F := fun y : Config 2 (n+1) =>
    (∏ i, ((Fin.cons g f : Fin (n+1) → RealTest) i) (y i)) • state G Δ (Fin.cons 0 l) y
  let H := fun p : Point 2 × Config 2 n =>
    g p.1 • ((∏ i, f i (p.2 i)) • state G Δ (Fin.cons 0 l) (Fin.cons p.1 p.2))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have hp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have he : F ∘ e = H := by
    funext p
    have heq : e p = (Fin.cons p.1 p.2 : Config 2 (n+1)) := by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    simp only [F,H,Function.comp_apply,heq,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_smul]
  have hi : Integrable H := by
    rw [← he]
    exact hp.integrable_comp_of_integrable (integrable hc _ hv)
  have hH : (fun x => g x • front G Δ l f x) = fun x => ∫ y, H (x,y) := by
    funext x
    exact (integral_smul (g x) _).symm
  rw [hH]
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ y, F y) = _
  rw [← integral_prod H hi,← he]
  exact (hp.integral_comp' F).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
