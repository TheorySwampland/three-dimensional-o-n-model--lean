module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local comparison on every fixed logarithmic window. Select
the largest errors and source residuals at admissible positions,
then test the original equations at just those moving layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

section
variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {a : ι → ℝ}
    {n : ι → ℕ}

/-- A sequence of positions lying eventually on some fixed
multiple of the logarithmic scale. -/
abbrev Position (l : Filter ι) (a : ι → ℝ) :=
  {i : ι → ℤ // ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ((i s).natAbs:ℝ) ≤ D * window a s}

/-- All such positions are eventually inside the outer window. -/
def Large (l : Filter ι) (a : ι → ℝ) (n : ι → ℕ) : Prop :=
  ∀ D : ℕ, ∀ᶠ s in l, depth a D s ≤ n s

theorem Position.size (i : Position l a) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ D * window a s := i.property

theorem Position.cover (ha : PositiveScale l a) (i : Position l a) :
    ∃ D : ℕ, ∀ᶠ s in l, (i.val s).natAbs ≤ depth a D s := by
  obtain ⟨D,hD,hd⟩ := i.size
  refine ⟨⌈D⌉₊,?_⟩
  filter_upwards [hd,ha.large] with s hs ht
  exact Nat.cast_le.mp (hs.trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil D)
    (zero_le_one.trans ht)).trans (lower_depth a _ s)))

theorem Large.inside (hn : Large l a n) (ha : PositiveScale l a) (i : Position l a) :
    ∀ᶠ s in l, (i.val s).natAbs ≤ n s := by
  obtain ⟨D,hD⟩ := i.cover ha
  exact (hD.and (hn D)).mono fun _ h => h.1.trans h.2

def Position.fixed (ha : PositiveScale l a) (i : ℤ) : Position l a :=
  ⟨fun _ => i, i.natAbs, Nat.cast_nonneg _, ha.large.mono fun _ h =>
    le_mul_of_one_le_right (Nat.cast_nonneg _) h⟩

def Position.next (ha : PositiveScale l a) (i : Position l a) : Position l a := by
  refine ⟨fun s => i.val s+1,?_⟩
  obtain ⟨D,hD,hd⟩ := i.size
  refine ⟨D+1,add_nonneg hD zero_le_one,?_⟩
  filter_upwards [hd,ha.large] with s hs ht
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add hs ht)
  exact_mod_cast (show (i.val s+1).natAbs ≤ (i.val s).natAbs+1 by omega)

/-- Select the largest error on a window. Bounds along arbitrary
admissible sequences thus imply a uniform interior bound. -/
theorem maximum (ha : PositiveScale l a) (D : ℕ) (z : ι → ℤ → E) :
    ∃ i : Position l a, ∀ s, (i.val s).natAbs ≤ depth a D s ∧
      ∀ j : ℤ, j.natAbs ≤ depth a D s → ‖z s j‖ ≤ ‖z s (i.val s)‖ := by
  have h (s : ι) : ∃ i : ℤ, i.natAbs ≤ depth a D s ∧
      ∀ j : ℤ, j.natAbs ≤ depth a D s → ‖z s j‖ ≤ ‖z s i‖ := by
    obtain ⟨i,hi,hm⟩ := exists_max_image (interval (depth a D s)) (fun j => ‖z s j‖)
      ⟨0,member.mpr (by simp)⟩
    exact ⟨i,member.mp hi,fun j hj => hm j (member.mpr hj)⟩
  choose i hi using h
  refine ⟨⟨i,(D:ℝ)+1,by positivity,?_⟩,hi⟩
  exact (ha.upper_depth D).mono fun s hs => (Nat.cast_le.mpr (hi s).1).trans hs

theorem uniform_bound (ha : PositiveScale l a) {z : ι → ℤ → E}
    (hz : ∀ i : Position l a, Tendsto (fun s => z s (i.val s)) l (𝓝 0)) (D : ℕ) :
    ∀ᶠ s in l, ∀ j : ℤ, j.natAbs ≤ depth a D s → ‖z s j‖ ≤ 1 := by
  obtain ⟨i,hi⟩ := maximum ha D z
  filter_upwards [(hz i).norm.eventually_le_const (by simp : ‖(0:E)‖ < (1:ℝ))] with s hs
  exact fun j hj => ((hi s).2 j hj).trans hs

theorem pair_bound (ha : PositiveScale l a) (z : ι → ℤ → E) (i : Position l a) :
    ∃ j : Position l a, (fun s => (z s (i.val s),z s (i.val s+1))) =O[l]
      fun s => ‖z s (j.val s)‖ := by
  obtain ⟨D,hD⟩ := i.cover ha
  obtain ⟨j,hj⟩ := maximum ha (D+2) z
  refine ⟨j,IsBigO.of_norm_eventuallyLE ?_⟩
  filter_upwards [ha.large,hD,ha.upper_depth D] with s hs hi hu
  have hi' : (i.val s).natAbs+1 ≤ depth a (D+2) s := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    refine (add_le_add ((Nat.cast_le.mpr hi).trans hu) hs).trans ?_
    refine le_trans ?_ (lower_depth a (D+2) s)
    push_cast
    exact le_of_eq (by ring)
  rw [Prod.norm_def]
  exact max_le ((hj s).2 _ (by omega)) ((hj s).2 _ (by omega))

theorem input_pair {x : ι → ℤ → E} (ha : PositiveScale l a)
    (hx : ∀ i : Position l a, Input l a (fun s => x s (i.val s))) (i : Position l a) :
    Input l a (fun s => (x s (i.val s),x s (i.val s+1))) := by
  intro ε he
  refine IsBigO.trans ?_ ((hx i ε he).norm_left.add (hx (i.next ha) ε he).norm_left)
  apply IsBigO.of_norm_le
  intro s
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

end

section
variable {ι H G X E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {a δ : ι → ℝ} {n : ι → ℕ} {m : ℕ} {L R : H →L[ℝ] G}
    {P : H →L[ℝ] X} {ρ K : ℝ} {U V : ι → ℤ → H →L[ℝ] G}

/-- The original linearized equation in the moving coefficients. -/
def action (U V : ι → ℤ → H →L[ℝ] G) (x : ι → ℤ → H) (s : ι) (i : ℤ) :=
  V s i (x s (i+1)) - U s i (x s i)

def size {Y : Type*} [NormedAddCommGroup Y] (x : ι → ℤ → Y) (i : Position l a) (s : ι) :=
  ‖x s (i.val s)‖

/-- The chosen error and the source are the supremum seminorms
over fixed multiples of the logarithmic scale. The testing norm
never involves the very largest outer window. -/
theorem estimates (B : Trichotomy E F L R P ρ K) (hρ : 0 < ρ) (hK : 0 < K)
    (hL : ‖R‖+‖L‖ ≤ K) (ha : PositiveScale l a) (hn : Large l a n)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    {z : ι → ℤ → H} (hz : ∀ i : Position l a, Tendsto (fun s => z s (i.val s)) l (𝓝 0))
    (hp : (fun s => P (z s 0)) =O[l] rate a (m+1)) (j : Position l a) :
    Estimates H G X l a m (size z j) (size (l := l) (a := a) (action U V z)) := by
  obtain ⟨C,hC,hb⟩ := hp.exists_pos
  obtain ⟨D,hD,hj⟩ := j.size
  refine ⟨modeCost ρ K,hK.trans_le (modeCost_ge _ hK.le),ρ,hρ,D,hD,?_⟩
  filter_upwards with T
  obtain ⟨i,hi⟩ := maximum ha T (action U V z)
  refine ⟨i,1,zero_le_one,C+1,by positivity,δ,hd,?_⟩
  filter_upwards [he,uniform_bound ha hz T,hb.bound,hj,hn T] with s hs hu hv ht hw
  have hc : 1 ≤ C+1 := le_add_of_nonneg_left hC.le
  have hr := (rate_pos a (m+1) s).le
  have hh := norm_nonneg (size (action U V z) i s)
  refine ⟨hs.1,B.test hK.le hL hu ?_ ?_ (fun t h => hs.2 t (member.mpr (h.le.trans hw))) ht ?_⟩
  · rw [Real.norm_of_nonneg hr] at hv
    exact hv.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_left hh) hr (by positivity))
  · intro t h
    have hm : ‖action U V z s t‖ ≤ ‖size (action U V z) i s‖ :=
      ((hi s).2 t h.le).trans (Real.le_norm_self _)
    exact hm.trans ((le_add_of_nonneg_right hr).trans
      (le_mul_of_one_le_left (add_nonneg hh hr) hc))
  · rw [size,norm_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hc

variable {x : ι → ℤ → H} {p : ι → FormalMultilinearSeries ℝ X (Sequence H)}
    {y : ι → X}

def difference (x : ι → ℤ → H) (p : ι → FormalMultilinearSeries ℝ X (Sequence H))
    (y : ι → X) (m : ℕ) (s : ι) (i : ℤ) := x s i - jet p m y s i

theorem small (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ i : Position l a, Input l a (fun s => x s (i.val s)))
    (hp : Growth l (fun s => layer (p s))) (h₀ : ∀ s, p s 0 = 0)
    (m : ℕ) (i : Position l a) :
    Tendsto (fun s => difference x p y m s (i.val s)) l (𝓝 0) := by
  obtain ⟨D,hD,ht⟩ := i.size
  have hz (s : ι) : layer (p s) (i.val s) 0 = 0 := by
    ext v; rw [layer_apply,h₀]; rfl
  have hb := (hp.moving ha hD ht).small ha hy hz m
  have he : (fun s => difference x p y m s (i.val s)) =O[l] rate a (9/10) :=
    ((hx i).small.sub hb).congr_left (fun s => by rw [difference,layer_jet])
  exact he.trans_tendsto (rate_small ha (by norm_num))

end

section
variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a : ι → ℝ} {m : ℕ} {U V : ι → ℤ → H →L[ℝ] G}
    {p : ι → FormalMultilinearSeries ℝ X (Sequence H)}
    {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {x : ι → ℤ → H} {y : ι → X}

/-- The actual equation, evaluated on two consecutive layers. Each
requested precision allows use of a higher actual truncation. -/
def Updates (l : Filter ι) (a : ι → ℝ) (U V : ι → ℤ → H →L[ℝ] G)
    (x : ι → ℤ → H) (q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G) : Prop :=
  ∀ i : Position l a, ∀ m : ℕ, ∃ k ≥ m, (fun s => action U V x s (i.val s) -
    jet (fun t => q t (i.val t)) k (fun t => (x t (i.val t), x t (i.val t+1))) s)
      =O[l] rate a (m+1/2)

theorem equation (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ i : Position l a, Input l a (fun s => x s (i.val s)))
    (hp : Growth l (fun s => layer (p s))) (h₀ : ∀ s, p s 0 = 0)
    (hq : Growth l q) (h₁ : ∀ s i, q s i 1 = 0) (hu : Updates l a U V x q)
    (i : Position l a)
    (hw : ∀ᶠ s in l, ∀ (k : ℕ) (v : Fin k → X),
      observation (U s) (V s) (i.val s) (p s k v) =
        (q s (i.val s)).comp (adjacent (p s) (i.val s)) k v) :
    ∃ j : Position l a, Nonempty (Equation X (H × H) G l a m
      (size (difference x p y m) j) (size (action U V (difference x p y m)) i)) := by
  obtain ⟨D,hD,hd⟩ := i.size
  obtain ⟨k,hk,hb⟩ := hu i m
  obtain ⟨j,hj⟩ := pair_bound ha (difference x p y m) i
  let A := fun s => observation (U s) (V s) (i.val s)
  refine ⟨j,⟨{
    y := y
    x := fun s => (x s (i.val s),x s (i.val s+1))
    u := fun s => action U V x s (i.val s)
    p := fun s => adjacent (p s) (i.val s)
    q := fun s => q s (i.val s)
    w := observe A p
    n := k
    large := hk
    letter := hy
    initial := ?_
    scale := input_pair ha hx i
    previous := hp.adjacent.moving ha hD hd
    update := hq.moving ha hD hd
    error := ?_
    actual := hb
    formal := ?_
    test := ?_ }⟩⟩
  · intro s
    apply ContinuousMultilinearMap.ext
    intro v
    rw [adjacent_apply,h₀]
    rfl
  · exact hj.congr_left fun s => by rw [adjacent_jet]; rfl
  · intro t _
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hw] with s hs
    have he : (q s (i.val s)).comp (adjacent (p s) (i.val s)) t = observe A p s t := by
      ext v
      exact (hs _ v).symm
    rw [he,sub_self,norm_zero]
    exact (rate_pos _ _ _).le
  · apply IsBigO.of_bound 1
    filter_upwards with s
    rw [one_mul,size,norm_norm,Green.residual,observe_jet,h₁,_root_.zero_apply,sub_zero]
    change ‖V s (i.val s) (x s (i.val s+1) - jet p m y s (i.val s+1)) -
      U s (i.val s) (x s (i.val s) - jet p m y s (i.val s))‖ ≤
      ‖V s (i.val s) (x s (i.val s+1)) - U s (i.val s) (x s (i.val s)) -
        (V s (i.val s) (jet p m y s (i.val s+1)) - U s (i.val s) (jet p m y s (i.val s)))‖
    rw [map_sub,map_sub]
    exact le_of_eq (congrArg (fun v : G => ‖v‖) (sub_sub_sub_comm _ _ _ _))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
