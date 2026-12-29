module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Moving

/-! Place the insertion at every fine site of the actual reading
box. These are the finite covariance terms to which the absolute
spatial summation criterion applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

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

open Restart.Layer (shiftMap potential_moderate potential_close region)

variable [DecidableEq ι] {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

def point (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f v : regular hk) (d : ι →₀ ℕ) (n : ℕ) (x : Site) :=
  if x ∈ box (combine n r) then
    covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n)) f (shiftMap hk hh x v) d
  else 0

theorem point_supported (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f v : regular hk) (d : ι →₀ ℕ) (n : ℕ) (x : Site) :
    Supported (cubes.box n) (point e hh h₀ f v d n x) := by
  unfold point
  split
  · exact bracket_supported ..
  exact Supported.zero _ _

theorem point_plain (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (j : ℕ → ℕ) (hj : ∀ n, n ≤ j n ∧ j n ≤ n+1) (f v : regular hk)
    (d : ι →₀ ℕ) (x : ℕ → Site) :
    let s := Stage.plain ι hk j hj
    restrict (allowed s x) (bracket (fun n => finiteWeights e h h₀ (j n)) s.window
      (fun _ => f) (moved hk hh x v) d) = fun n => point e hh h₀ f v d (j n) (x n) := by
  intro s
  funext n
  by_cases hx : x n ∈ box (combine (j n) r)
  · rw [restrict,ite_eq_left (show allowed s x n from hx),point,ite_eq_left hx]
    rfl
  rw [restrict,ite_eq_right (show ¬ allowed s x n from hx),point,ite_eq_right hx]

theorem point_changes (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f v : regular hk) (d : ι →₀ ℕ) (x : ℕ → Site) :
    Small (fun n => point e hh h₀ f v d (n+1) (x n) - point e hh h₀ f v d n (x n)) := by
  have hl (n : ℕ) : n ≤ n+1 ∧ n+1 ≤ n+1 := ⟨Nat.le_succ _,le_rfl⟩
  have hr (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have h₁ := moving (Stage.plain ι hk (fun n => n+1) hl) (Stage.plain ι hk id hr)
    he hh h₀ x f v d
  dsimp only at h₁
  rw [Stage.plain_eq e h₀ _ hl,Stage.plain_eq e h₀ _ hr,
    point_plain e hh h₀ _ hl,point_plain e hh h₀ _ hr] at h₁
  exact h₁

theorem point_limit (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (f v : regular hk) (d : ι →₀ ℕ) (x : Site) :
    Tendsto (fun n => (point e hh h₀ f v d n x).val) atTop
      (𝓝 (covariance T f (shiftMap hk hh x v) d).val) := by
  have ht := (bracket_limit he hh hT f (shiftMap hk hh x v) d).tends
  have hb := ht.add (tendsto_const_nhds (x := (covariance T f (shiftMap hk hh x v) d).val))
  simp only [sub_add_cancel,zero_add] at hb
  refine hb.congr' ?_
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx := Critical.mem_box_norm.mpr (hN.trans (Nat.cast_le.mpr (hn.trans (Tree.le_combine n r))))
  rw [point,ite_eq_left hx]
  rfl

theorem point_sum (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f v : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n))
      f (potential hk n v) d)
      (fun n => ∑ x ∈ box (combine n r), point e hh h₀ f v d n x) := by
  have hm : RowBound (finiteWeights e h h₀) := finite_moderate hh e h₀
  have hb := bracket_close cubes.box hm (Moderate.const f) (potential_moderate hk hh v)
    (w' := finiteWeights e h h₀) (fun _ => Close.refl _) (Close.refl _)
    (potential_close hk hh v) d
  have hu (n : ℕ) :
      (∑ x ∈ box (combine n r), point e hh h₀ f v d n x) =
      covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n)) f
        (region hk hh v (combine n r)) d := by
    rw [region,covariance_sum]
    exact sum_congr rfl fun x hx => by rw [point,ite_eq_left hx]
  simp_rw [hu]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
