module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Window

/-! The synthesis operator of the current table, and its homogeneous insertions, in a
finite Gram factorization. See onset/jump.md (3)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

variable {V C : Type} [Fintype C] {J K d : ℕ} {F G : Pair.Form V} {Z : Entry V → C → ℝ}

/-- A realization is only needed up to the maximum order in the slab. -/
def Realizes (J : ℕ) (G : Pair.Form V) (Z : Entry V → C → ℝ) : Prop :=
  ∀ a b : Entry V, a.1 ≤ J → b.1 ≤ J → ∑ t, Z a t * Z b t = Pair.value G a b

private theorem eq_of_pair {f g : C → ℝ}
    (h : ∑ t, f t * f t = ∑ t, g t * f t) (h' : ∑ t, f t * g t = ∑ t, g t * g t) :
    ∀ t, f t = g t := by
  have h₀ : ∑ t, (f t - g t)^2 = 0 := by
    simp only [sq, sub_mul, mul_sub, sum_sub_distrib]
    rw [h,h']
    ring
  exact fun t => sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h₀ t (mem_univ _)))

open scoped MatrixOrder in
/-- A Gram synthesis preserving all permutations of the slots. -/
theorem realize [Fintype V] [DecidableEq V] (J : ℕ) (h : Kernel (Pair.value G))
    (hp : ∀ r (π : Equiv.Perm (Fin r)) (x : Fin r → V) b,
      Pair.value G ⟨r,x ∘ π⟩ b = Pair.value G ⟨r,x⟩ b) :
    ∃ Z : Entry V → Old V (J+1) → ℝ, Realizes J G Z ∧ Lift.Symmetric Z := by
  let p : Old V (J+1) → Entry V := fun x => ⟨x.1.val,x.2⟩
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h.posSemidef p).nonneg
  let Z : Entry V → Old V (J+1) → ℝ := fun a t =>
    if ha : a.1 ≤ J then W t ⟨⟨a.1,Nat.lt_succ_of_le ha⟩,a.2⟩ else 0
  have hz : Realizes J G Z := by
    intro a b ha hb
    have := congrArg (fun M => M ⟨⟨a.1,Nat.lt_succ_of_le ha⟩,a.2⟩ ⟨⟨b.1,Nat.lt_succ_of_le hb⟩,b.2⟩) hW
    simpa [Z,ha,hb,p,star_eq_conjTranspose,Matrix.mul_apply] using this.symm
  refine ⟨Z,hz,fun r π x => ?_⟩
  by_cases hr : r ≤ J
  · apply eq_of_pair
    all_goals rw [hz _ _ hr hr,hz _ _ hr hr,hp]
  · simp [Z,hr]

omit [Fintype C] in
/-- The finite convolution defining the synthesis after insertion. -/
theorem exists_adds (U : (Fin d → V) → ℝ) (Z : Entry V → C → ℝ) :
    ∃ Z', Lift.Adds U Z Z' := by
  let f (k : ℕ) (x : Fin (d+k) → V) c :=
    ∑ S : Pick d k, U (S.split x).1 * Z ⟨k,(S.split x).2⟩ c
  refine ⟨fun a c => if h : d ≤ a.1 then f (a.1-d) (a.2 ∘ Fin.cast (Nat.add_sub_of_le h)) c else 0,
    fun a ha c => dite_eq_right (not_le.mpr ha),fun k x c => ?_⟩
  have aux (n : ℕ) (e : d+n = d+k) : f n (x ∘ Fin.cast e) c = f k x c := by
    obtain rfl := Nat.add_left_cancel e
    rfl
  exact (dite_eq_left (Nat.le_add_right d k)).trans (aux _ _)

theorem Realizes.single (hZ : Realizes J G Z) (hF : Pair.Natural F) (hG : Pair.Natural G)
    {Z' : Entry V → C → ℝ} (h : Lift.Adds (Pair.atom d F) Z Z') (a b : Entry V)
    (ha : a.1 ≤ J) (hb : b.1 ≤ J) :
    ∑ t, Z' a t * Z b t = Pair.single d F G a b := by
  rcases lt_or_ge a.1 d with h₁|h₁
  · simp [Pair.single_short _ _ _ _ h₁,h.1 _ h₁]
  rcases a with ⟨r,x⟩
  change d ≤ r at h₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₁
  change d+k ≤ J at ha
  simp only [h.2,sum_mul,Pair.single_eq hF hG]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [hZ _ _ (show k ≤ J by omega) hb]

/-- Row weights including the live condition. -/
def weighted (j : ℕ) (χ : Cell J K V → ℝ) (Z : Entry V → C → ℝ) :
    Matrix (Cell J K V) C ℝ :=
  Matrix.of fun a c => if j < Report.final a then χ a * Z (Report.table a) c else 0

theorem weighted_product (j : ℕ) (χ χ' : Cell J K V → ℝ)
    {Z' : Entry V → C → ℝ} {M : Entry V → Entry V → ℝ}
    (h : ∀ a b : Entry V, a.1 ≤ J → b.1 ≤ J → ∑ t, Z a t * Z' b t = M a b) :
    weighted j χ Z * (weighted j χ' Z')ᵀ = raise Report.final χ χ' Report.table j M := by
  ext a b
  rw [Matrix.mul_apply, raise, of_apply]
  by_cases ha : j < Report.final a <;> by_cases hb : j < Report.final b <;>
    simp only [weighted,of_apply,transpose_apply,ha,hb,ite_true,ite_false,false_and,
      and_false,and_self,mul_zero,zero_mul,sum_const_zero]
  rw [← h _ _ (Nat.le_of_lt_succ a.1.isLt) (Nat.le_of_lt_succ b.1.isLt),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Realizes.gram (hZ : Realizes J G Z) (j : ℕ) (χ : Cell J K V → ℝ) :
    weighted j χ Z * (weighted j χ Z)ᵀ = lift Report.final χ Report.table j (Pair.value G) :=
  weighted_product j χ χ hZ

theorem Realizes.reduced (hZ : Realizes J G Z) {u : ℕ} (hu : u ≤ J)
    (w : (Fin u → V) → ℝ) :
    let N := Matrix.of fun x c => w x * Z ⟨u,x⟩ c
    N * Nᵀ = groupMatrix w (fun y => (⟨u,y⟩ : Entry V)) (Pair.value G) := by
  ext x y
  simp only [Matrix.mul_apply,of_apply,transpose_apply,groupMatrix]
  rw [← hZ _ _ hu hu,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
