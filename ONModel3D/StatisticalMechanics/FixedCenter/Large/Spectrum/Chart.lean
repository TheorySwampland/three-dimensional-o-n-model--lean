module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Retain
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Window

/-! Coordinates on a cube adapted to the layers of the alternating table,
for each of its two parts, center/frequency.md, lines 40–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Angle (core)

variable {m d : ℕ}

/-- The site with the given layer and transverse coordinates. -/
def chart (r : Bool) (n s z : ℤ) : Site := bif r then ![-s,s-n,z] else ![n-s,s,z]

def start (r : Bool) (m d : ℕ) : ℤ := bif r then -2 * (m - d) + 2 else 2 * d

def begins (r : Bool) (m d : ℕ) : ℤ := bif r then -(m - d) + 1 else d

theorem plane_chart {L L' K : ℕ} (r : Bool) (a : Index L L' K) (n s z : ℤ) :
    plane (freqOf r a) (chart r n s z) = phase (z * angle a.1) *
      (phase (s * angle a.2.1) * phase (n * (angle a.2.2 - angle a.2.1 / 2))) := by
  rw [plane,← phase_add,← phase_add]
  congr 1
  cases r <;>
  · simp only [Fin.sum_univ_three,freqOf,Bool.cond_true,Bool.cond_false,direct,reverse,chart,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast
    ring

theorem sum_core {M : Type*} [AddCommMonoid M] (h : 2 * d ≤ m) (r : Bool) (f : Site → M) :
    ∑ y ∈ core m d, f y = ∑ n ∈ Finset.Ico (start r m d) (start r m d + (2 * width m d : ℕ)),
      ∑ s ∈ Finset.Ico (begins r m d) (begins r m d + width m d),
        ∑ z ∈ Finset.Ico (d : ℤ) (d + width m d),
          if chart r n s z ∈ core m d then f (chart r n s z) else 0 := by
  classical
  have hw : ((width m d : ℕ) : ℤ) = m - 2 * d := by unfold width; omega
  let N := Finset.Ico (start r m d) (start r m d + (2 * width m d : ℕ))
  let S := Finset.Ico (begins r m d) (begins r m d + width m d)
  let Z := Finset.Ico (d : ℤ) (d + width m d)
  let g (y : Site) : ℤ × ℤ × ℤ := bif r then (-(y 0 + y 1),-y 0,y 2) else (y 0 + y 1,y 1,y 2)
  have h1 : ∑ n ∈ N, ∑ s ∈ S, ∑ z ∈ Z, (if chart r n s z ∈ core m d then f (chart r n s z)
      else 0) = ∑ q ∈ (N ×ˢ (S ×ˢ Z)).filter (fun q => chart r q.1 q.2.1 q.2.2 ∈ core m d),
        f (chart r q.1 q.2.1 q.2.2) := by
    rw [Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_product]
  rw [h1]
  have hc (y : Site) : chart r (g y).1 (g y).2.1 (g y).2.2 = y := by
    funext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals cases r <;> simp [chart,g]
  have hg (q : ℤ × ℤ × ℤ) : g (chart r q.1 q.2.1 q.2.2) = q := by
    obtain ⟨n,s,z⟩ := q
    cases r <;> simp [chart,g]
  refine Finset.sum_nbij' g (fun q => chart r q.1 q.2.1 q.2.2) (fun y hy => ?_)
    (fun q hq => (Finset.mem_filter.mp hq).2) (fun y _ => hc y) (fun q _ => hg q)
    fun y _ => by rw [hc]
  have hy' := Angle.mem_core.mp hy
  have h0 := hy' 0
  have h1 := hy' 1
  have h2 := hy' 2
  rw [Finset.mem_filter]
  refine ⟨?_,by rwa [hc]⟩
  simp only [N,S,Z,Finset.mem_product,Finset.mem_Ico]
  cases r <;>
  · simp only [g,start,begins,Bool.cond_true,Bool.cond_false]
    push_cast [hw]
    omega

/-- A function on the cube in the adapted coordinates. -/
def pull (r : Bool) (m d : ℕ) (V : Site → ℝ) (n s z : ℤ) : ℂ :=
  open Classical in if chart r n s z ∈ core m d then (V (chart r n s z) : ℂ) else 0

theorem boxEnergy_pull (h : 2 * d ≤ m) (r : Bool) (V : Site → ℝ) :
    boxEnergy (width m d) (start r m d) (begins r m d) d (pull r m d V) =
      ∑ y ∈ core m d, V y^2 := by
  classical
  rw [sum_core h r (fun y => V y^2),boxEnergy]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun z _ => ?_
  unfold pull
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [norm_zero,sq,zero_mul]

theorem reading_pull {L L' K : ℕ} (h : 2 * d ≤ m) (r : Bool) (V : Site → ℝ)
    (a : Index L L' K) :
    reading (width m d) (start r m d) (begins r m d) d (pull r m d V) (angle a.1)
      (angle a.2.1) (angle a.2.2 - angle a.2.1 / 2) =
        ∑ y ∈ core m d, (V y : ℂ) * plane (freqOf r a) y := by
  classical
  rw [sum_core h r (fun y => (V y : ℂ) * plane (freqOf r a) y),reading]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun z _ => ?_
  unfold pull
  split_ifs
  · rw [plane_chart]
  · rw [zero_mul]

variable {P L L' K : ℕ} [NeZero L] [NeZero L'] [NeZero K]

/-- The part of the table carried by the retained waves. -/
def kept (r : Bool) (L L' K : ℕ) [NeZero L] [NeZero L'] [NeZero K] (x : Site) : ℂ :=
  ∑ a ∈ retained L L' K, coefOf r a * plane (freqOf r a) x

/-- The remaining waves. -/
def lost (r : Bool) (L L' K : ℕ) [NeZero L] [NeZero L'] [NeZero K] (x : Site) : ℂ :=
  ∑ a ∈ (retained L L' K)ᶜ, coefOf r a * plane (freqOf r a) x

theorem kept_add_lost (r : Bool) (x : Site) :
    (part L L' K (side1 r) x : ℂ) = kept r L L' K x + lost r L L' K x := by
  rw [part_eq,kept,lost,Finset.sum_add_sum_compl]

theorem average_lost (hP0 : 0 < P) (hP : Fold.period L L' K ∣ P) (hLK : 4 * L ≤ K) (r : Bool) :
    average P (fun x => ‖lost r L L' K x‖^2) ≤ 4 * L / K := by
  have h := average_plane (S := (retained L L' K)ᶜ) (ω := freqOf r) hP0
    (fun a _ z => freqOf_period hP r a z) (fun a _ b _ hab => freqOf_distinct r hab) (coefOf r)
  refine le_trans (le_of_eq ?_) (sum_lost_le (L := L) (L' := L') hLK)
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [norm_coefOf]

theorem average_kept {l k₀ : ℕ} (hP0 : 0 < P) (hP : Fold.period L L' K ∣ P) (hd : 2 * d ≤ m)
    (hL : L ≤ 2*l) (hL' : L' ≤ 2*l) (hK : K ≤ 2*k₀) (r : Bool) (V : Site → ℝ) :
    average P (fun x => ‖∑ y ∈ core m d, (V y : ℂ) * kept r L L' K (x + y)‖^2) ≤
      harvest l k₀ (width m d) (start r m d) (begins r m d) d (pull r m d V) L L' K := by
  let c (a : Index L L' K) : ℂ := coefOf r a * ∑ y ∈ core m d, (V y : ℂ) * plane (freqOf r a) y
  have he (x : Site) : ∑ y ∈ core m d, (V y : ℂ) * kept r L L' K (x + y) =
      ∑ a ∈ retained L L' K, c a * plane (freqOf r a) x := by
    simp only [kept,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [c,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [plane_add]
    ring
  simp only [he]
  rw [average_plane (S := retained L L' K) (ω := freqOf r) hP0
    (fun a _ z => freqOf_period hP r a z) (fun a _ b _ hab => freqOf_distinct r hab) c]
  refine le_trans (le_of_eq ?_) (sum_retained_le hL hL' hK _ _ _ _)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [reading_pull hd,norm_mul,mul_pow,norm_coefOf]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
