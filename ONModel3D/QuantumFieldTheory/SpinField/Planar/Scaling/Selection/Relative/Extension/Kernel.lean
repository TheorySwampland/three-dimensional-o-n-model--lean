module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Lift

/-! Vanishing on every stationary arc up to the first force term
is the finite-jet criterion for membership in the force ideal. The
lift here uses ordinary truncation as its parameter reduction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Selection.Terminal Selection.Valuation Selection.Projection MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι α : Type} [Fintype ι] {F : ι → Formal ι} {T : Observation ι α}
    {z : α} {p q : Formal ι} {n : ℕ}

theorem lift (φ : Formal ι →ₐ[ℂ] Jet ℂ n) (hl : IsLocalHom φ) :
    ∃ a : Arc ι, IsLocalHom a ∧ (readJet n).comp a = φ := by
  choose t ht using fun i => reduction_surjective n (φ (X i))
  have hz (i) : PowerSeries.constantCoeff (t i) = 0 := by
    rw [← constant_reduction n,ht]
    by_contra hn
    have hu := isUnit_of_map_unit φ (X i) (Jet.isUnit_iff.mpr hn)
    exact (isUnit_constantCoeff _ hu).ne_zero (constantCoeff_X i)
  have hs := hasSubst_of_constantCoeff_zero hz
  let a : Arc ι := substAlgHom hs
  have ha : IsLocalHom a := by
    refine ⟨fun p hp => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    intro h
    apply (isUnit_constantCoeff _ hp).ne_zero
    rw [show a p = subst t p from substAlgHom_apply hs p]
    exact constantCoeff_subst_eq_zero hs hz h
  have := readJet_local n
  refine ⟨a,ha,jet_ext ⟨fun p hp =>
    isUnit_of_map_unit a p (isUnit_of_map_unit (readJet n) _ hp)⟩ hl ?_⟩
  intro i
  rw [AlgHom.comp_apply,show a (X i) = t i from substAlgHom_X hs i]
  exact ht i

theorem same_iff :
    p - q ∈ forceIdeal F ↔ ∀ a : Arc ι, IsLocalHom a → ∀ n : ℕ,
      (∀ i, ∀ l ≤ n, PowerSeries.coeff l (a (F i)) = 0) →
        PowerSeries.coeff n (a p) = PowerSeries.coeff n (a q) := by
  simp only [forceIdeal,Ideal.mem_iInf,RingHom.mem_ker]
  constructor
  · intro h a ha n hf
    have := readJet_local n
    have hl : IsLocalHom ((readJet n).comp a) :=
      ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
    have hz := h n _ hl (fun i => (reduction_zero n _).mpr (hf i))
    have he := (reduction_zero n (a (p-q))).mp hz n le_rfl
    rwa [map_sub,map_sub,sub_eq_zero] at he
  intro h n φ hφ hf
  obtain ⟨a,ha,rfl⟩ := lift φ hφ
  apply (reduction_zero n (a (p-q))).mpr
  intro k hk
  rw [map_sub,map_sub,sub_eq_zero]
  exact h a ha k fun i l hl => (reduction_zero n _).mp (hf i) l (hl.trans hk)

theorem Agrees.sub (h : Agrees F T z p) (hq : Agrees F T z q) :
    p - q ∈ forceIdeal F :=
  same_iff.mpr fun a ha n hf => (h a ha n hf).symm.trans (hq a ha n hf)

theorem Agrees.congr (h : Agrees F T z p) (he : p - q ∈ forceIdeal F) :
    Agrees F T z q :=
  fun a ha n hf => (h a ha n hf).trans (same_iff.mp he a ha n hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
