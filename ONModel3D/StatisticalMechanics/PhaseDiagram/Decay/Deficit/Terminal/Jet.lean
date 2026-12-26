module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Ordinary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Mix

/-! Changes in the coefficients removed by a corrected exponential. The auxiliary
reading can depend on the slot, so some slots may remain unprojected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {Ω V I J : Type} [DecidableEq J] [DecidableEq I]

/-- The mean of the corrected exponential, with arbitrary removed blocks K. -/
def jet (F : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (K : Family J V) : Family J V :=
  fun A x => F fun ω => wick (pull (block A) (K.at x)) (fun i => Q (x i) ω) univ

variable {F : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {K H : Family J V}

def coefficients (K : Family J V) (x : J → V) : Series J ℝ := fun B => K B fun i => x i

theorem jet_extend (hF : LinearOn F Q) (K : Family J V) (A : Finset J) (x : J → V) :
    jet F Q K A (fun i => x i) =
      (moment F (fun i => Q (x i)) * expo (-coefficients K x)) A := by
  rw [← mean_wick (hF _ x),jet]
  refine congrArg F (funext fun ω => ?_)
  rw [wick_block (B := A) (coefficients K x)]
  refine wick_congr _ fun B _ _ => ?_
  have h : B.map (block A) ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  exact Family.at_extend _ x h

theorem jet_empty (F : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (K : Family J V) {B : Finset J}
    (hb : B = ∅) (x : ↥B → V) : jet F Q K B x = F (fun _ => 1) := by
  have : IsEmpty ↥B := ⟨fun i => (show i.val ∉ B by simp [hb]) i.property⟩
  rw [jet]
  refine congrArg F (funext fun ω => ?_)
  rw [univ_eq_empty,wick_eq,expo_empty]

/-- Formula (7) or (12), according to the two choices of coefficients. -/
theorem jet_change (hF : LinearOn F Q) (K H : Family J V) :
    jet F Q K = (jet F Q H).mul (H.add K.neg).exp := by
  ext A y
  rcases isEmpty_or_nonempty V with hV | hV
  · have he : A = ∅ := eq_empty_of_forall_notMem fun i hi => hV.elim (y ⟨i,hi⟩)
    subst A
    rw [Family.mul,Series.mul_empty,Family.at_apply _ _ subset_rfl,Family.at_apply _ _ subset_rfl,
      Family.exp,expo_empty,mul_one,jet_empty _ _ _ rfl,jet_empty _ _ _ rfl]
  obtain ⟨x,rfl⟩ := exists_extend y
  let k := coefficients K x
  let h := coefficients H x
  have e : moment F (fun i => Q (x i)) * expo (-k) =
      moment F (fun i => Q (x i)) * expo (-h) * expo (h-k) := by
    rw [mul_assoc,← expo_add]
    congr 2
    abel
  rw [jet_extend hF,e,Family.mul]
  refine Series.mul_congr (fun B hB => ?_) fun B hB => ?_
  · rw [Family.at_extend _ x hB,jet_extend hF]
  · rw [Family.exp_at _ _ hB]
    refine expo_congr fun C hC _ => ?_
    rw [Family.at_extend _ x (hC.trans hB),Series.sub_apply,sub_eq_add_neg]
    rfl

theorem wick_shift (k : Series J ℝ) (x u : J → ℝ) :
    wick k (fun i => x i - u i) = wick (k + single u) x := by
  have h : single (fun i => x i - u i) = single x - single u := by
    ext A
    by_cases hA : #A = 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp hA
      simp [single,Series.sub_apply]
    · simp [single,Series.sub_apply,hA]
  rw [wick_eq,wick_eq,h]
  congr 1
  abel

/-- Removed coefficients for a slot-dependent auxiliary reading and a linear shift. -/
def tuned (E : (Ω → ℝ) → ℝ) (P : J → V → Ω → ℝ) (u : J → V → ℝ) : Family J V :=
  fun A x => Tensor.cumulant E (fun a : ↥A => P a (x a)) univ +
    if #A = 1 then ∏ a : ↥A, u a (x a) else 0

def toMap (φ : I ↪ J) (A : Finset I) : ↥A ≃ ↥(A.map φ) :=
  Equiv.ofBijective (fun i => ⟨φ i.val,mem_map_of_mem _ i.property⟩)
    ⟨fun i j hij => Subtype.ext (φ.injective (Subtype.mk.inj hij)), fun j => by
      obtain ⟨i,hi,hj⟩ := mem_map.mp j.property
      exact ⟨⟨i,hi⟩,Subtype.ext hj⟩⟩

theorem jet_tuned (E F : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (P : J → V → Ω → ℝ)
    (u : J → V → ℝ) (B : Finset J) (x : ↥B → V) :
    jet F Q (tuned E P u) B x =
      F (Tensor.corrected (Tensor.cumulant E fun a : ↥B => P a (x a))
        fun a σ => Q (x a) σ - u a (x a)) := by
  refine congrArg F (funext fun ω => ?_)
  rw [corrected_eq]
  erw [wick_shift (cumul E fun a : ↥B => P a (x a)) (fun i => Q (x i) ω) (fun i : ↥B => u i (x i))]
  refine wick_congr _ fun A _ hA => ?_
  have h : A.map (block B) ⊆ B := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  rw [pull,Family.at_apply _ _ h,tuned,Series.add_apply,single,card_map]
  let e := toMap (block B) A
  have : Nonempty ↥A := ⟨⟨hA.choose,hA.choose_spec⟩⟩
  congr 1
  · have he := cumulant_map E e.toEmbedding
      (fun a : ↥(A.map (block B)) => P a.val (x ⟨a,h a.property⟩)) (B := univ) univ_nonempty
    rw [map_univ_equiv] at he
    refine he.trans ?_
    have hx := cumulant_map E (block A) (fun a : ↥B => P a.val (x a)) (B := univ) univ_nonempty
    rw [map_block] at hx
    exact hx.symm
  · rw [← e.prod_comp,← prod_coe_sort A]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
