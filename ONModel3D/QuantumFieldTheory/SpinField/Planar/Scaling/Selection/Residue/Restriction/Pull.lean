module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Factor

/-! Read a moving expansion along a moving vector of ordinary series.
The cutoff is fixed before either limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Asymptotics Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter σ} {m : ℕ}

/-- Agreement through the indicated degree, inclusive. -/
def Agrees (l : Filter σ) (m : ℕ) (u : σ → ℕ → E) (b : ℕ → E) : Prop :=
  ∀ i ≤ m, Tendsto (fun s => u s i) l (𝓝 (b i))

def poly (m : ℕ) (u : σ → ℕ → E) (x : ℝ × σ) : E :=
  ∑ i ∈ range (m+1), power i x • u x.2 i

def pull (p : σ → FormalMultilinearSeries ℝ E F)
    (v : σ → FormalMultilinearSeries ℝ ℝ E) (s : σ) : ℕ → F :=
  ((p s).comp (v s)).coeff

def arg (v : σ → FormalMultilinearSeries ℝ ℝ E) (m : ℕ) : ℝ × σ → E :=
  jet (v ∘ Prod.snd) m Prod.fst

theorem agrees_iff {u : σ → ℕ → E} {b : ℕ → E} :
    Agrees l m u b ↔
      (fun x => poly m u x - poly m (fun _ => b) x) =o[testing l] power m := by
  have he : (fun x => poly m u x - poly m (fun _ => b) x) =
      (fun x => ∑ i ∈ range (m+1), power i x • (u x.2 i - b i)) := by
    simp only [poly, smul_sub, sum_sub_distrib]
  rw [he]
  constructor
  · intro h
    refine IsLittleO.fun_sum (A := fun i (x : ℝ × σ) => power i x • (u x.2 i - b i)) ?_
    intro i hi
    exact negligible (tendsto_sub_nhds_zero_iff.mpr (h _ (Nat.le_of_lt_succ
      (mem_range.mp hi)))) i m
  intro h i hi
  exact tendsto_sub_nhds_zero_iff.mp (extract (u := fun i s => u s i - b i) h hi)

theorem bounded_change {ι : Type*} {k : Filter ι} {φ : ι → σ}
    {p : σ → FormalMultilinearSeries ℝ E F} (hp : BoundedCoeff l p)
    (h : Tendsto φ k l) : BoundedCoeff k (p ∘ φ) :=
  fun i => (hp i).comp_tendsto h

theorem bounded_comp {p : σ → FormalMultilinearSeries ℝ E F}
    {q : σ → FormalMultilinearSeries ℝ F G}
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) :
    BoundedCoeff l (fun s => (q s).comp (p s)) := by
  intro n
  refine IsBigO.fun_sum (A := fun (c : Composition n) s =>
    (q s).compAlongComposition (p s) c) ?_
  intro c _
  have hprod : (fun s => ∏ i, ‖p s (c.blocksFun i)‖) =O[l] fun _ => (1:ℝ) := by
    simpa only [prod_const_one] using IsBigO.finsetProd (s := univ)
      (f := fun i s => ‖p s (c.blocksFun i)‖) (g := fun _ _ => (1:ℝ))
      (l := l) (fun i _ => (hp _).norm_left)
  refine (IsBigO.of_norm_le fun s => (q s).compAlongComposition_norm (p s) c).trans ?_
  simpa only [one_mul] using (hq _).norm_left.mul hprod

variable {p : σ → FormalMultilinearSeries ℝ E F} {v : σ → FormalMultilinearSeries ℝ ℝ E}

theorem arg_order (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0) (m : ℕ) :
    arg v m =O[testing l] Prod.fst := by
  have ht := (bounded_change hv visits).tail parameter (Nat.zero_le m)
  have he (x : ℝ × σ) : jet (v ∘ Prod.snd) 0 Prod.fst x = 0 := by
    simp only [jet_eq_sum, Nat.zero_add, sum_range_one, term, Function.comp_apply, h₀,
      _root_.zero_apply]
  simpa only [arg, he, sub_zero, Nat.zero_add, pow_one, isBigO_norm_right] using ht

theorem composed (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hp : BoundedCoeff l p) (m : ℕ) :
    (fun x => jet (p ∘ Prod.snd) m (arg v m) x - poly m (pull p v) x)
      =o[testing l] power m := by
  have he (x : ℝ × σ) :
      jet (fun i : ℝ × σ => (p i.2).comp (v i.2)) m Prod.fst x = poly m (pull p v) x := by
    simp only [jet_eq_sum, term, apply_eq_pow_smul_coeff, poly, power, pull]
  have ht := (bounded_change hv visits).compose (bounded_change hp visits)
    (fun s => h₀ s.2) parameter m
  simp only [← norm_pow, isBigO_norm_right] at ht
  exact (ht.trans_isLittleO (next m)).congr_left fun x =>
    congrArg (jet (p ∘ Prod.snd) m (arg v m) x - ·) (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
end
