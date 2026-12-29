module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Order

/-! Use the weak balance equation at unit separation in place of a
second measured radius. Convergence on the finite triangular list suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal UniqueCFT.Rigidity Measured MvPowerSeries Reference
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing inducedGroup inducedSpace)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue read origin)
open scoped Topology

variable {ι α A : Type} [Fintype ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {p : Pattern A → MvPowerSeries ι ℝ}

namespace Reflection

variable [Fintype A] [DecidableEq ι]
variable (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

/-- A single balance motion at one fixed configuration suffices. Read
only the slots that occur in the logarithmic transport polynomial. -/
def AxialReadings (τ : ℝ) (p : Pattern A → MvPowerSeries ι ℝ)
    (H : ℕ → Kernel A (QuotientRing ι F M)) : Prop :=
  let _ := inducedGroup (Jet ℂ n)
  let _ := inducedSpace (Jet ℂ n)
  let D := Axis.rate τ (Axis.advance ψ)
  ∃ (e : Ward.Position) (W : Ward.Kernel (Fin 2) (Column ι n) (Jet ℂ n)),
    e ⬝ᵥ e = 1 ∧
    Ward.Holds (Ward.Velocity.balance e) (LinearMap.toContinuousLinearMap D) W (Ward.pairAt e) ∧
    ∀ i j : ι, ∀ a b : ℕ, a+b ≤ n → ∀ L : Dual ℂ (Jet ℂ n),
      let u := (D^a) (Axis.unit i)
      let v := (D^b) (Axis.unit j)
      Tendsto (fun s => L (measurement ψ p (H s) u v))
        atTop (𝓝 (L (W (Ward.pairAt e) ![u,v])))

theorem AxialReadings.marked {τ : ℝ} {H : ℕ → Kernel A (QuotientRing ι F M)}
    (h : AxialReadings ψ τ p H) :
    Marked τ (Axis.advance ψ) Axis.unit (fun s => project ψ ((H s).gram p)) := by
  let _ := inducedGroup (Jet ℂ n)
  let _ := inducedSpace (Jet ℂ n)
  obtain ⟨e,W,he,hW,hp⟩ := h
  let D := Axis.rate τ (Axis.advance ψ)
  intro i j a b hab L
  have ht := (hp i j (a+1) b (by omega) L).sub (hp i j a (b+1) (by omega) L)
  have hi := Ward.pair_balance he hW ((D^a) (Axis.unit i)) ((D^b) (Axis.unit j))
  have heq : W (Ward.pairAt e) ![(D^(a+1)) (Axis.unit i),(D^b) (Axis.unit j)] =
      W (Ward.pairAt e) ![(D^a) (Axis.unit i),(D^(b+1)) (Axis.unit j)] := by
    rw [pow_succ' D a,pow_succ' D b,mul_apply_eq_comp,mul_apply_eq_comp]
    exact hi
  unfold D at heq
  simpa only [measurement_eq,map_sub,heq,sub_self] using ht

end Reflection

open Reflection
variable [Fintype A] [DecidableEq ι] [MeasurableSpace A]

theorem Cotangent.Record.test_of_ward (u : Cotangent.Record T F hz M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (H : ℕ → Kernel A (QuotientRing ι F M)) {τ : ℝ} (ht : τ ≠ 0)
    (q : Letters A) (hp : ∀ z, constantCoeff (p z) = frequency q z)
    (hbase : ∀ i j, Tendsto (fun s =>
      ((H s).changeRing (residue F M hz).toRingHom).pair (frequency q)
        (origin ι ∘ variation p i) (origin ι ∘ variation p j)) atTop (𝓝 (G i j)))
    (hobs : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      AxialReadings ψ τ p H) :
    Nonempty (Test F T hz G M) := by
  obtain ⟨R,hR⟩ := u.coframe
  let B := fun s => pull R ((H s).gram p)
  have hsym (s i j) : B s i j = B s j i :=
    swap R _ (fun _ _ => Kernel.pair_swap _ _ _ _) i j
  have ht' (i j) : Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j)) :=
    (hbase i j).congr fun s => (Detector.ordinary q p F M hz hp (H s) i j).trans
      (residue_cancel ((H s).gram p) u.initial hR i j).symm
  apply u.test_of_marked hd B hsym ht'
  intro k hk ψ
  obtain ⟨_,hf⟩ := u.sense ψ hk
  rw [Cotangent.measured] at hf
  exact ⟨τ,ht,hf.marked hR ((hobs k hk ψ).marked ψ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
