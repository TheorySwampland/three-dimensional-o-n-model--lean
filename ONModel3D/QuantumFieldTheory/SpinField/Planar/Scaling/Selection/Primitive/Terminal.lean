module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Path

/-! From a one-parameter leading term comparison and an endpoint
calculation to the transverse test. Only stationary arcs need the
second parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open MvPolynomial Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)
open PowerSeries (coeff constantCoeff derivative)

abbrev Arc (ι : Type) := MvPowerSeries ι ℂ →ₐ[ℂ] Series
abbrev Response (ι : Type) := Arc ι → ι → Series

variable {ι : Type} [Fintype ι] {n : ℕ} {F : ι → MvPowerSeries ι ℂ}
    {G : Response ι}

/-- Along every centered one-parameter arc the measured response has
the same first nonzero vector coefficient as the formal force. -/
def Reads (F : ι → MvPowerSeries ι ℂ) (G : Response ι) : Prop :=
  ∀ a : Arc ι, IsLocalHom a → SameLeading (fun i => a (F i)) (G a)

/-- Convergent representatives of the reduced stationary set. -/
def Reduced (F : ι → MvPowerSeries ι ℂ) (g : Set (convergent ι)) : Prop :=
  ∀ a : Arc ι, IsLocalHom a → ((∀ i, a (F i) = 0) ↔ ∀ p ∈ g, a (inclusion ι p) = 0)

/-- The response on high-power substitutions has a coefficientwise
limit. Its first n transverse coefficients are read from the given
convergent polynomials at the base arc. -/
def Endpoint (F : ι → MvPowerSeries ι ℂ) (G : Response ι)
    (L : ι → Fin n → AnalyticDirection ι n) : Prop :=
  ∀ a : Arc ι, IsLocalHom a → (∀ i, a (F i) = 0) →
  ∀ v : ι × Fin n → Series, (∀ i, constantCoeff (v i) = 0) →
  ∀ A : MvPowerSeries ι ℂ →ₐ[ℂ] Plane, (∀ p, constantCoeff (A p) = a p) →
    (∀ i, derivative (A (MvPowerSeries.X i)) = speed v i) →
    ∃ (H : ℕ → ι → Plane) (Y : ι → Plane),
      (∀ N c i, diagonal N c (H N i) = G ((diagonal N c).comp A) i) ∧
      Converges H Y ∧ (∀ i, coeff 0 (Y i) = 0) ∧
      ∀ i (j : Fin n), coeff (j.val+1) (Y i) =
        eval₂Hom a.toRingHom v (map (inclusion ι) (L i j))

theorem Endpoint.test {L : ι → Fin n → AnalyticDirection ι n} (h : Endpoint F G L)
    (hr : Reads F G) (a : Arc ι) (ha : IsLocalHom a) (hf : ∀ i, a (F i) = 0)
    (v : ι × Fin n → Series) (hv : ∀ i, constantCoeff (v i) = 0) :
    (∀ i, ∀ j ≤ n, eval₂Hom a.toRingHom v (coefficientPolynomial n j (F i)) = 0) ↔
      ∀ i j, eval₂Hom a.toRingHom v (map (inclusion ι) (L i j)) = 0 := by
  obtain ⟨A,hA,hd,hp⟩ := path a v
  obtain ⟨H,Y,he,ht,hz,hy⟩ := h a ha hf v hv A hA hd
  have hc : Comparison (fun i => A (F i)) H := by
    intro N c
    rw [show (fun i => diagonal N c (H N i)) = G ((diagonal N c).comp A) from funext (he N c)]
    exact hr _ (local_diagonal a ha A hA N c)
  simp only [← hp,← hy]
  rw [hc.through ht n]
  constructor
  · exact fun hh i j => hh i _ j.isLt
  intro hh i j hj
  cases j with
  | zero => exact hz i
  | succ j => exact hh i ⟨j,hj⟩

theorem Reads.probe {g : Set (convergent ι)} (hr : Reads F G)
    (hg : Reduced F g) (ht : ∀ n, ∃ L : ι → Fin n → AnalyticDirection ι n, Endpoint F G L) :
    AnalyticProbe F := by
  intro n
  obtain ⟨L,hL⟩ := ht n
  let S : Set (AnalyticDirection ι n) :=
    (C '' g) ∪ Set.range (fun z : ι × Fin n => L z.1 z.2)
  refine ⟨S,fun a ha v hv => ?_⟩
  constructor
  · intro h
    have hf (i : ι) : a (F i) = 0 := by
      have he := h i 0 (Nat.zero_le _)
      rw [coefficientPolynomial,term,eval₂Hom_C] at he
      exact he
    rintro _ (⟨p,hp,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
    · rw [map_C,eval₂Hom_C]
      exact (hg a ha).mp hf p hp
    exact (hL.test hr a ha hf v hv).mp h i j
  intro h
  have hf : ∀ i, a (F i) = 0 := by
    apply (hg a ha).mpr
    intro p hp
    have he := h (C p) (Or.inl ⟨p,hp,rfl⟩)
    rw [map_C,eval₂Hom_C] at he
    exact he
  exact (hL.test hr a ha hf v hv).mpr fun i j => h _ (Or.inr ⟨(i,j),rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
