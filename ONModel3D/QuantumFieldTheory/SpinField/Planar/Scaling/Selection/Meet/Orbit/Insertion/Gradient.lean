module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Linear

/-! The complete normalized response depends only on the root
gradients of the potential coefficients. We use a single exterior
representative at every order, with no upper bound on its radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (gradient outer_potential potentialMap)

variable {v : Row ι hk}

theorem Close.tends {f g : ℕ → regular hk} (h : Close f g) :
    Tendsto (fun n => (f n).val - (g n).val) atTop (𝓝 0) := by
  have hm : Summable (fun n => ‖(f n).val - (g n).val‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (h 2 le_rfl 0)
    intro n
    rw [weight,pow_zero,one_mul]
    exact Moment.two_le le_rfl (regular_moment (f n - g n) 2)
  exact hm.of_norm.tendsto_atTop_zero

theorem gradient_stage (hh : Homogeneous q) (e : Estimates hk) (h₀ : h 0 = 0)
    (v₀ : v 0 = 0) (hz : ∀ d, gradient hh e 0 (v d - h d) = 0) :
    ∃ s : Stage ι hk, s.level = id ∧ ∀ d,
      Close (fun n => s.full h n d) (fun n => potential hk n (v d)) := by
  choose Y N hm hc hs using fun d => outer_potential hk hh e (hz d)
  let P (n : ℕ) (d : ι →₀ ℕ) := if d = 0 then 0 else Y d n
  have hp (d : ι →₀ ℕ) : Moderate (fun n => P n d) := by
    by_cases hd : d = 0
    · simp only [P,hd,ite_true]
      exact Moderate.zero hk
    simp only [P,ite_eq_right hd]
    exact hm d
  have hu (d : ι →₀ ℕ) : ∀ᶠ n in atTop,
      ∃ M : ℕ, Supported (box M \ box (combine n r / 2)) (P n d) := by
    refine .of_forall fun n => ⟨N d n,?_⟩
    unfold P
    split
    · exact Supported.zero _ _
    exact hs d n
  let s : Stage ι hk := ⟨id,fun n => ⟨le_rfl,Nat.le_succ n⟩,P,
    fun n => ite_eq_left rfl,hp,hu⟩
  refine ⟨s,rfl,fun d => ?_⟩
  by_cases hd : d = 0
  · subst d
    simp only [s.full_zero h₀,v₀,potential_zero]
    exact Close.refl _
  have ht := (hc d).symm.add (Close.refl (fun n => potential hk n (h d)))
  have he (n : ℕ) : potential hk n (v d - h d) = potential hk n (v d) - potential hk n (h d) :=
    map_sub (potentialMap hk n) _ _
  have ha : (fun n => potential hk n (v d - h d)) + (fun n => potential hk n (h d)) =
      (fun n => potential hk n (v d)) := by
    funext n
    rw [Pi.add_apply,he,sub_add_cancel]
  rw [ha] at ht
  simpa only [Stage.full,s,P,ite_eq_right hd,id_eq,Pi.add_def] using ht

variable [DecidableEq ι]

theorem Screen.gradient_close (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (v₀ : v 0 = 0) (hz : ∀ d, gradient hh e 0 (v d - h d) = 0)
    (d : ι →₀ ℕ) (f : regular hk) :
    Close (fun n => read (finiteWeights e h h₀ n) (cubes.box n) f d)
      (fun n => read (finiteWeights e v v₀ n) (cubes.box n) f d) := by
  obtain ⟨s,hl,hc⟩ := gradient_stage hh e h₀ v₀ hz
  have hi (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have hs := (Stage.plain ι hk id hi).compare s he hh h₀ f d
  have hw : s.window = cubes.box := by
    funext n
    rw [Stage.window,hl,id_eq]
  rw [Stage.plain_eq e h₀ id hi,hw] at hs
  let u : Potential ι hk := fun n a => potential hk n (v a)
  have hu (n) : u n 0 = 0 := by unfold u; rw [v₀,potential_zero]
  have hb := s.full_bound hh h
  have hz' := close_entry e (s.full_zero h₀) hu hb hc
  exact hs.trans (close_response cubes.box (moderate_entry e (s.full_zero h₀) hb)
    (Moderate.const f) hz' (Close.refl _) d)

theorem Screen.gradient_eq (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    {v₀ : v 0 = 0} (hz : ∀ d, gradient hh e 0 (v d - h d) = 0)
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (hU : Approaches (finiteWeights e v v₀) cubes.box U) : T = U := by
  funext d
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique ((hT d f).sub (hU d f))
    (he.gradient_close hh h₀ v₀ hz d f).tends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
