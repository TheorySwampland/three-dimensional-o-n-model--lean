module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Reading

/-! The scalar readings and marker action are taken on one
finite stationary algebra. After projection to a jet, the calibration
uses the intrinsic Euler velocity and no choice of its top coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Terminal Selection.Valuation Measured
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

namespace Measured

def readPair {A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (ψ : A →ₐ[ℝ] RealJet n) (b : A × A) : Jet ℂ n :=
  (ψ b.1).val + algebraMap ℂ (Jet ℂ n) Complex.I * (ψ b.2).val

def projected {A κ : Type} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (K : ι → κ → A) (U : Module.End A (κ → A)) (ψ : A →ₐ[ℝ] RealJet n)
    (D : Operator ι n) (x : Column ι n) : Prop :=
  ∃ P : (κ → A) →+ Column ι n,
    (∀ c v, P (c • v) = (ψ c).val • P v) ∧
    (∀ j i, Jet.constant ℂ n (P (K j) i) = if j = i then 1 else 0) ∧
    (∀ j, P (U (K j) - K j) = evolution D (P (K j))) ∧
    columns (P ∘ K) (fun i => euler n (x i)) = fun i => euler n (x i)

end Measured

def ResponseSystem (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, let A := QuotientRing ι F M
    ∃ (κ : Type) (K : ι → κ → A) (U : Module.End A (κ → A)) (q : α → A × A),
      (∀ j, U (K j) - K j = ∑ l, read F M (MvPowerSeries.pderiv j (F l)) • K l) ∧
      ∀ n ≤ M, ∀ ψ : A →ₐ[ℝ] RealJet n,
        let x := fun i => (ψ (read F M (MvPowerSeries.X i))).val
        let y := readPair ψ ∘ q
        Equation T x y ∧ projected K U ψ (generator T y) x

variable {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}

omit [Fintype ι] [DecidableEq ι] in
theorem Measured.evaluated_X {M n : ℕ} (hn : n ≤ M) (a : Arc ι)
    (hl : IsLocalHom ((readJet n).comp a))
    (hf : ∀ i, ((readJet n).comp a) (complexSeries ι (F i)) = 0) (i : ι) :
    (evaluate F M _ hn hl hf (read F M (MvPowerSeries.X i))).val =
      reduction n (a (MvPowerSeries.X i)) := by
  rw [evaluate_val,arc_read]
  have he : complexSeries ι (MvPowerSeries.X i) = MvPowerSeries.X i :=
    MvPowerSeries.map_X _ _
  rw [he]
  rfl

theorem ResponseSystem.reading (h : ResponseSystem F T) : QuotientReading F T := by
  intro z N
  obtain ⟨M,hm,_,_,_,q,_,ht⟩ := h N
  refine ⟨M,hm,(q z).1,(q z).2,fun n hn b _ hl hf => ?_⟩
  let ψ := evaluate F M _ hn hl hf
  exact (ht n hn ψ).1.agrees (evaluated_X hn b hl hf) z

theorem ResponseSystem.along (h : ResponseSystem F T)
    (h0 : ∀ i j, T.seed (T.shift (T.row i) j) = 0) :
    MarkerAlong (fun i => complexSeries ι (F i)) T.response := by
  intro a ha n hf
  obtain ⟨M,hm,κ,K,U,q,hk,ht⟩ := h n
  have hl : IsLocalHom ((readJet n).comp a) := by
    have := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  let ψ := evaluate F M ((readJet n).comp a) hm hl hf
  let y := readPair ψ ∘ q
  have hx (i : ι) : (ψ (read F M (MvPowerSeries.X i))).val =
      reduction n (a (MvPowerSeries.X i)) := evaluated_X hm a hl hf i
  obtain ⟨he,P,hP,hN,hU,hv⟩ := ht n hm ψ
  refine ⟨generator T y,columns (P ∘ K),he.infinitesimal h0,normalized_columns hN,?_,?_,
    he.velocity hx⟩
  · apply top_velocity
    simpa only [hx] using hv
  apply intertwining
  intro j
  refine Eq.trans ?_ (hU j)
  rw [hk,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP,complexSeries_pderiv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end

/-! The measured response generator has zero constant term. At the
zeroth jet the marker perturbation vanishes by intertwining, the
truncated exponential is linear, and the projected columns are normalized. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Terminal Measured
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}

theorem ResponseSystem.initial (h : ResponseSystem F T) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0) (i j : ι) :
    T.seed (T.shift (T.row i) j) = 0 := by
  obtain ⟨M,hm,κ,K,U,q,hk,ht⟩ := h 0
  let ψ : QuotientRing ι F M →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp (residue F M hz)
  let y := readPair ψ ∘ q
  obtain ⟨he,P,hP,hN,hU,_⟩ := ht 0 hm ψ
  have hp (l : ι) : (ψ (read F M (MvPowerSeries.pderiv j (F l)))).val = 0 := by
    have hz' : ψ (read F M (MvPowerSeries.pderiv j (F l))) = 0 := by
      rw [show ψ = (Algebra.ofId ℝ (RealJet 0)).comp (residue F M hz) from rfl,
        AlgHom.comp_apply,residue_read,hd,map_zero]
    rw [hz']
    rfl
  have hu : evolution (generator T y) (P (K j)) = 0 := by
    rw [← hU j,hk,map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hP,hp]
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,zero_mul,Pi.zero_apply]
  have hgen : generator T y (P (K j)) = 0 := by
    funext l
    simpa only [evolution,zero_add,Finset.range_one,Finset.sum_singleton,Nat.factorial_one,
      Nat.cast_one,inv_one,map_one,pow_one,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      one_mul] using congrFun hu l
  have hh := congrArg (Jet.constant ℂ 0) (congrFun hgen i)
  change Jet.constant ℂ 0 (columns _ (P (K j)) i) = Jet.constant ℂ 0 0 at hh
  rw [columns_apply,map_sum] at hh
  have hc (l) : Jet.constant ℂ 0 (y (T.shift (T.row i) l)) = T.seed (T.shift (T.row i) l) :=
    (he _).1
  simpa [map_mul,hN,hc,ite_mul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
