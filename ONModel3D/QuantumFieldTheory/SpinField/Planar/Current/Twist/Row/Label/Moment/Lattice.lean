module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pattern
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Pass from words with site positions to actual finite graph labels.
This only uses a permutation of occurrences. The site map need not
be injective outside the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge Arm
open NonGaussian.Relative.Weak (State)
open StatisticalMechanics.PhaseDiagram XY
open XY.Current (monomial_mul monomial_single)
open Scaling.Thermal.Length.Arrival (four)

section

variable {α I : Type} {P : α → I} {L U : List α} {X Y : List I}

theorem pull {V : List I} (h : (L.map P).Perm V) :
    ∃ R, L.Perm R ∧ R.map P = V := by
  have he := List.mem_permutations.mpr h.symm
  rw [← List.map_permutations] at he
  obtain ⟨R,hr,hR⟩ := List.mem_map.mp he
  exact ⟨R,(List.mem_permutations.mp hr).symm,hR⟩

theorem pull_split (h : (L.map P).Perm (X++Y)) :
    ∃ M N, L.Perm (M++N) ∧ M.map P = X ∧ N.map P = Y := by
  obtain ⟨R,hr,hR⟩ := pull h
  refine ⟨R.take X.length,R.drop X.length,?_,?_,?_⟩
  · rwa [List.take_append_drop]
  · rw [List.map_take,hR,List.take_append_length]
  rw [List.map_drop,hR,List.drop_append_length]

theorem pull_pair {a b : I} (h : Stock (L.map P) [a,b]) :
    ∃ x z, Stock L [x,z] ∧ P x = a ∧ P z = b := by
  obtain ⟨W,hw⟩ := h
  obtain ⟨M,N,hp,hM,_⟩ := pull_split hw
  have hl : M.length = 2 := by simpa using congrArg List.length hM
  have he := List.eq_getElem_of_length_eq_two M hl
  obtain ⟨x,z,he'⟩ : ∃ x z, M = [x,z] := ⟨_,_,he⟩
  rw [he'] at hp hM
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hM
  exact ⟨x,z,⟨N,hp⟩,hM⟩

theorem Stock.map (h : Stock L U) (P : α → I) : Stock (L.map P) (U.map P) := by
  obtain ⟨R,hr⟩ := h
  exact ⟨R.map P,by rw [← List.map_append];exact hr.map P⟩

end

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {X Y U W N : List Site} {H b g C : ℝ}

structure Placement (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (b g H C : ℝ) (X Y U W N : List Site) : Prop where
  pos : 0 ≤ C
  pair : 0 ≤ H
  full : ∀ x ∈ X++U++W, q (P x) = 1
  count : U.length = X.length
  lower : g^X.length ≤ C * (State.ofGraph G q P).read (labels X / labels U)
  single : ∀ x ∈ X++W, ∀ a ∈ U, response G q (P x) (P a) ≤ g
  double : ∀ x ∈ X, ∀ a d, Stock U [a,d] → four G (P x) (P x) (P a) (P d) q ≤ g*b
  separated : ∀ A T J F M V, X.Perm (A++T) → U.Perm (J++F) → W.Perm (M++V) →
    A.length+J.length+M.length = 2 →
      (State.ofGraph G q P).read (leftWord T Y (A++V) (J++N)) ≤
        C * b^(T.length+Y.length) * g^(1+V.length) * (if M=[] then H else 1)

theorem Placement.estimate (h : Placement G q P b g H C X Y U W N) :
    Estimate G q b g H C (X.map P) (Y.map P) (U.map P) (W.map P) (N.map P) := by
  refine ⟨h.pos,h.pair,?_,by simp only [List.length_map,h.count],?_,?_,?_,?_⟩
  · intro x hx
    rw [← List.map_append,← List.map_append] at hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact h.full z hz
  · simpa only [State.ofGraph,map_div,relabel_labels,List.length_map] using h.lower
  · intro x hx a ha
    rw [← List.map_append] at hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact h.single _ hz _ hd
  · intro x hx a d hstock
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,v,hu,rfl,rfl⟩ := pull_pair hstock
    exact h.double _ hz _ _ hu
  intro i j s
  obtain ⟨A,T,hx,ha,ht⟩ := pull_split s.original
  obtain ⟨J,F,hu,hj,_⟩ := pull_split s.auxiliary
  obtain ⟨M,V,hw,hm,hv⟩ := pull_split s.external
  have hc := s.chosen.length_eq
  simp only [← ha,← hj,← hm,List.length_append,List.length_map,List.length_cons,
    List.length_nil] at hc
  have he := h.separated A T J F M V hx hu hw (by omega)
  simp only [← ha,← ht,← hj,← hm,← hv,List.length_map,List.map_eq_nil_iff]
  simpa only [State.ofGraph,leftWord,map_div,map_mul,map_pow,relabel_labels,List.map_append]
    using he

open MeasureTheory
open Scaling.Thermal.Length.Return (Active)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site} {m : ℕ}

/-- Comparison with a free state on the interior window. The upper
comparison is needed only for finitely many bounded-length words. -/
structure Bulk (ν : ProbabilityMeasure (SpinConfiguration 2))
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I) (D : Finset Site)
    (m : ℕ) : Prop where
  full : ∀ x ∈ D, q (P x) = 1
  lower : ∀ x ∈ D, ∀ y ∈ D, twoPoint ν (x-y)/2 ≤ response G q (P x) (P y)
  upper : ∀ X Y A N : List Site, X.length+Y.length+A.length+N.length ≤ m+4 →
    2*X.length+A.length = 2*Y.length+N.length →
    (∀ x ∈ X++Y++(A++N), x ∈ D) →
      (State.ofGraph G q P).read (leftWord X Y A N) ≤ 2*Dipole.corr ν (leftWord X Y A N)

variable {x y a d : Site}

omit [DecidableEq I] in
theorem Bulk.pair_eq (h : Bulk ν G q P D m) (hx : x ∈ D) (hy : y ∈ D) :
    (State.ofGraph G q P).pair x y = response G q (P x) (P y) := by
  simp only [State.pair,State.ofGraph,response,h.full x hx,h.full y hy,Real.sqrt_one,
    one_mul,map_div,relabel_evaluation]

omit [DecidableEq I] in
theorem Bulk.pair (h : Bulk ν G q P D m) (hν : Active ν) (hx : x ∈ D) (hy : y ∈ D) :
    (State.ofGraph G q P).pair x y ≤ 2 * twoPoint ν (x-y) := by
  have hh := h.upper [] [] [x] [y] (by simp only [List.length_nil,List.length_cons];omega) (by rfl) (by
    intro u hu
    simp only [List.nil_append,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact hx
    exact hy)
  simp only [leftWord,labels_nil,labels_cons,div_one,one_pow,mul_one,one_mul,hν.corr_dipole] at hh
  exact hh

theorem Bulk.three (h : Bulk ν G q P D m) (hx : x ∈ D) (ha : a ∈ D) (hd : d ∈ D) :
    four G (P x) (P x) (P a) (P d) q ≤ 2 * fourPoint ν x x a d := by
  have hh := h.upper [x] [] [] [a,d] (by simp only [List.length_nil,List.length_cons];omega) (by rfl) (by
    intro u hu
    simp only [List.append_nil,List.nil_append,List.singleton_append,List.mem_cons,
      List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact hx
    · exact ha
    exact hd)
  simp only [leftWord,labels_nil,labels_cons,div_one,mul_one,sq] at hh
  rw [four,Sector.residual_eq]
  simp only [Sector.ratePower_add,Current.ratePower_single,Function.comp_apply,
    h.full x hx,h.full a ha,h.full d hd,Real.sqrt_one,one_mul,monomial_mul,monomial_single,pow_one]
  simp only [State.ofGraph,map_div,map_mul,relabel_evaluation] at hh
  exact hh

open Dipole.Label (Far)
open Threshold (axial)

variable {s r : ℕ} {C₀ R u : ℝ}

theorem Outside.size (h : Outside ν u s (X++Y++U) W N H) :
    W.length ≤ 1 ∧ N.length ≤ 1 := by
  rcases h with ⟨rfl,rfl,_⟩|⟨_,_,rfl,rfl,_⟩ <;> simp

theorem Bulk.placement (h : Bulk ν G q P D m) (hν : Active ν)
    (hp : Profile ν m r s b u C₀) (hr : 0 < r) (hs : 72*r ≤ s)
    (hb : 0 ≤ b) (hg : 0 < g) (hu : axial ν r ≤ u)
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hrate : u ≤ R*g) (hC : 2*C₀*R^2 ≤ C)
    (hH : 0 ≤ H) (he : Outside ν u s (X++Y++U) W N H)
    (hsep : (X++Y++U).Pairwise (Far s)) (hm : X.length+Y.length ≤ m)
    (hxy : X.length = Y.length+1) (hc : U.length = X.length)
    (hX : ∀ z ∈ X, z ∈ D) (hY : ∀ z ∈ Y, z ∈ D) (hU : ∀ z ∈ U, z ∈ D)
    (hW : ∀ z ∈ W, z ∈ D) (hN : ∀ z ∈ N, z ∈ D)
    (hl : g^X.length ≤ C * (State.ofGraph G q P).read (labels X / labels U))
    (h₁ : ∀ x ∈ X++W, ∀ a ∈ U, response G q (P x) (P a) ≤ g)
    (h₂ : ∀ x ∈ X, ∀ a d, Stock U [a,d] → four G (P x) (P x) (P a) (P d) q ≤ g*b) :
    Placement G q P b g H C X Y U W N := by
  refine ⟨le_trans (by positivity) hC,hH,?_,hc,hl,h₁,h₂,?_⟩
  · intro z hz
    apply h.full
    simp only [List.mem_append] at hz
    rcases hz with (hz|hz)|hz
    · exact hX _ hz
    · exact hU _ hz
    exact hW _ hz
  intro A T J F M V hx hv hw hm'
  have hi := hp.words hν hr hs hu hsep he hm hxy hx hv hw hm'
  obtain ⟨hw₁,hn₁⟩ := he.size
  have ht₁ := hx.length_eq
  have ht₂ := hw.length_eq
  rw [List.length_append] at ht₁ ht₂
  have hlen : W.length = N.length := by
    rcases he with ⟨rfl,rfl,_⟩|⟨_,_,rfl,rfl,_⟩ <;> rfl
  have ha : T.length+Y.length+(A++V).length+(J++N).length ≤ m+4 := by
    rw [List.length_append,List.length_append]
    omega
  have hc' : 2*T.length+(A++V).length = 2*Y.length+(J++N).length := by
    rw [List.length_append,List.length_append]
    omega
  have hd : ∀ z ∈ T++Y++((A++V)++(J++N)), z ∈ D := by
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz|hz)|(hz|hz)|(hz|hz)
    · exact hX _ (hx.mem_iff.mpr (List.mem_append_right _ hz))
    · exact hY _ hz
    · exact hX _ (hx.mem_iff.mpr (List.mem_append_left _ hz))
    · exact hW _ (hw.mem_iff.mpr (List.mem_append_right _ hz))
    · exact hU _ (hv.mem_iff.mpr (List.mem_append_left _ hz))
    exact hN _ hz
  have hh : 0 ≤ if M=[] then H else 1 := by split <;> first | exact hH | exact zero_le_one
  have hu' := (hν.axial_nonneg r).trans hu
  have hj : u^(1+V.length) ≤ R^2 * g^(1+V.length) := by
    refine (pow_le_pow_left₀ hu' hrate _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) (by positivity)
  refine ((h.upper _ _ _ _ ha hc' hd).trans (mul_le_mul_of_nonneg_left hi zero_le_two)).trans ?_
  let L := if M=[] then H else 1
  calc
    _ ≤ 2 * (C₀ * b^(T.length+Y.length) * (R^2*g^(1+V.length)) * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj
        (by positivity)) hh) zero_le_two
    _ = 2*C₀*R^2 * b^(T.length+Y.length) * g^(1+V.length) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) hh

def WordBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I) (D : Finset Site)
    (n : ℕ) : Prop :=
  ∀ X Y : List Site, X.length = Y.length → X.length ≤ n →
    (∀ x ∈ X, x ∈ D) → (∀ y ∈ Y, y ∈ D) →
    fourier G.charge (G.weaken q) (labels (X.map P) / labels (Y.map P)) ≤
      2 * Dipole.corr ν (labels X / labels Y)

omit [DecidableEq I] in
theorem WordBound.bulk (h : WordBound ν G q P D (2*m+8))
    (hf : ∀ x ∈ D, q (P x) = 1)
    (hl : ∀ x ∈ D, ∀ y ∈ D, twoPoint ν (x-y)/2 ≤ response G q (P x) (P y)) :
    Bulk ν G q P D m := by
  refine ⟨hf,hl,?_⟩
  intro X Y A N hm hb hi
  have ht : leftWord X Y A N = labels (X++X++A) / labels (Y++Y++N) := by
    simp only [leftWord,labels_join,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  rw [ht]
  simp only [State.ofGraph,map_div,relabel_labels]
  refine h _ _ (by simp only [List.length_append];omega)
    (by simp only [List.length_append];omega) ?_ ?_
  · intro z hz
    simp only [List.mem_append,or_self] at hz
    apply hi
    simp only [List.mem_append]
    exact hz.elim (fun hz => .inl (.inl hz)) (fun hz => .inr (.inl hz))
  intro z hz
  simp only [List.mem_append,or_self] at hz
  apply hi
  simp only [List.mem_append]
  exact hz.elim (fun hz => .inl (.inr hz)) (fun hz => .inr (.inr hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
