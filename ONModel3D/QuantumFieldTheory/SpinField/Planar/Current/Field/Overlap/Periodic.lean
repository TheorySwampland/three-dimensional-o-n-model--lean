module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Bound

/-! The physical square on the two replicas. Choose alternating signs
on the ordered labels and a single volume threshold for all words in
the prescribed finite cube, including all of their translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open Filter NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram Susceptibility.Average
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (mean_shift)
open Trail (word)
open scoped Topology

variable {ν : State} {δ A h : ℝ} {m : ℕ} {L : Side} {I V E : Type}

def evenSet (m : ℕ) := Finset.univ.filter fun i : Fin m => i.val % 2 = 0

def oddSet (m : ℕ) := Finset.univ.filter fun i : Fin m => i.val % 2 = 1

theorem partition (m : ℕ) :
    Disjoint (evenSet m) (oddSet m) ∧ (evenSet m).card + (oddSet m).card = m := by
  have hd : Disjoint (evenSet m) (oddSet m) := by
    rw [Finset.disjoint_left]
    simp [evenSet,oddSet]
  have he : evenSet m ∪ oddSet m = Finset.univ := by
    ext i
    simp [evenSet,oddSet]
    omega
  exact ⟨hd,by rw [← Finset.card_union_of_disjoint hd,he,Finset.card_univ,Fintype.card_fin]⟩

theorem same_size (hm : Even m) : (evenSet m).card = (oddSet m).card := by
  obtain ⟨n,rfl⟩ := hm
  refine Finset.card_bij' (fun i hi => ⟨i.val+1,?_⟩) (fun j hj => ⟨j.val-1,?_⟩) ?_ ?_ ?_ ?_
  all_goals simp [evenSet,oddSet,Fin.ext_iff] at *
  all_goals intros
  all_goals omega

def alternatingCharge (x : Fin m → V) : XY.Charge V :=
  word x ((evenSet m).val + (evenSet m).val) / word x ((oddSet m).val + (oddSet m).val)

private theorem shift_word (z : Cube L) (x : I → Cube L) (P : Multiset I) (σ : Cube L → Spin 2) :
    word (fun i => z + x i) P (XY.points _ σ) =
      word x P (XY.points _ (torusShift z σ)) := by
  induction P using Multiset.induction_on with
  | empty => simp [word]
  | cons i P ih =>
    rw [word,word,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    change XY.point (σ (z + x i)) * word (fun a => z + x a) P (XY.points _ σ) =
      XY.point (σ (z + x i)) * word x P (XY.points _ (torusShift z σ))
    rw [ih]

theorem shift (hh : 0 ≤ h) (z : Cube L) (x : Fin m → Cube L) :
    (rotor L hh).read (alternatingCharge (fun i => z + x i)) =
      (rotor L hh).read (alternatingCharge x) := by
  let F (σ : Cube L → Spin 2) := XY.re (alternatingCharge x (XY.points _ σ))
  have hf : Continuous F := XY.continuous_re.comp
    ((alternatingCharge x).continuous.comp (XY.points _).continuous)
  rw [Rotor.read_spin,Rotor.read_spin,rotor_spin,← mean_shift betaChi (project L) 0 h hf z]
  refine congrArg _ (funext fun σ => ?_)
  exact congrArg XY.re (congrArg₂ (· / ·) (shift_word z x _ σ) (shift_word z x _ σ))

theorem limit (hh : 0 < h) (x : Fin m → Site) :
    Tendsto (fun L : Side => (rotor L hh.le).read (alternatingCharge (project L ∘ x)))
      atTop (𝓝 (neutral h x (evenSet m) (oddSet m))) := by
  refine (Trail.word_limit hh (double x (evenSet m)) (double x (oddSet m))).congr fun L => ?_
  simp only [alternatingCharge,word,double,Multiset.map_add,Multiset.map_map,Function.comp_def]

theorem periodic_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a : ℝ, 0 < a ∧ ∀ m k : ℕ, Even m → ∃ K : ℝ, 0 < K ∧
    ∀ i : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^(i+k))) →
      ∀ o : Site, ∀ F : Finset Site, Four.Fits F o (i+k) →
      ∀ᶠ L : Side in atTop, ∀ z : Cube L, ∀ x : Fin m → F,
        NearLeg.separated (2^i) x →
        (rotor L hh.le).read (alternatingCharge (fun j => z + project L (x j).val)) ^ 2 ≤
          K * (amplitude ν (2^(i+k)) ^ 2) ^ m := by
  obtain ⟨a,ha,hb⟩ := separated_bound hν hδ hA hy
  refine ⟨a,ha,fun m k hm => ?_⟩
  obtain ⟨K,hK,ht⟩ := hb m k
  refine ⟨(2*K)^2,by positivity,fun i h hh hu o F hf => ?_⟩
  have hx (x : Fin m → F) :
      ∀ᶠ L : Side in atTop, NearLeg.separated (2^i) x →
        (rotor L hh.le).read (alternatingCharge (fun j => project L (x j).val)) ≤
          2 * K * amplitude ν (2^(i+k)) ^ m := by
    by_cases hs : NearLeg.separated (2^i) x
    · have he := ht i h hh hu o F hf (fun j => (x j).val) (fun j => (x j).property)
        (fun j l hjl => Nat.cast_le.mp (by rw [Charge.Tail.radius_sub]; exact hs hjl :
          (↑((2:ℕ)^i) : ℝ) ≤ ↑(Charge.Tail.radius ((x j).val - (x l).val))))
        _ _ (partition m).1 (partition m).2 (same_size hm)
      have hp := amplitude_pos hν (2^(i+k))
      have hd := he.trans_lt (mul_lt_mul_of_pos_right
        (lt_mul_of_one_lt_left hK (by norm_num : (1:ℝ) < 2)) (pow_pos hp m))
      filter_upwards [(limit hh _).eventually_lt_const hd] with L hL _
      exact hL.le
    exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [eventually_all.mpr hx] with L hL z x hs
  rw [shift,← pow_mul, Nat.mul_comm 2 m,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ ((rotor L hh.le).read_nonneg _) (hL x hs) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
