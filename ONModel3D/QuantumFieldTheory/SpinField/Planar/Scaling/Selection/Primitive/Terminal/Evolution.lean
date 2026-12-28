module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.System

/-! The weighted coefficient recursion provides the required endpoint
limit. The zeroth transverse term vanishes by the one-variable comparison
on a stationary base arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation

variable {ι : Type} {E : Degree → Type*}
    [∀ r, TopologicalSpace (E r)] [∀ r, AddCommGroup (E r)] [∀ r, Module ℂ (E r)]

abbrev Surface (ι : Type) := MvPowerSeries ι ℂ →ₐ[ℂ] Plane

def control (A : Surface ι) (r : Degree) (i : ι) : ℂ :=
  coeff r.2 (coeff r.1 (A (MvPowerSeries.X i)))

variable (D : System ι E)

def System.output (A : Surface ι) (w : Degree → Degree → ℂ) (i : ι) : Plane :=
  PowerSeries.mk fun j => PowerSeries.mk fun k =>
    D.read (j,k) (D.solve w (control A) (j,k)) i

theorem System.output_coeff (A : Surface ι) (w : Degree → Degree → ℂ) (i : ι) (j k : ℕ) :
    coeff k (coeff j (D.output A w i)) = D.read (j,k) (D.solve w (control A) (j,k)) i := by
  rw [output,coeff_mk,coeff_mk]

variable [∀ r, ContinuousAdd (E r)] [∀ r, ContinuousSMul ℂ (E r)]

theorem System.limit (A : Surface ι) :
    Converges (fun N => D.output A (ratio N)) (D.output A terminalRatio) := by
  intro i j k
  simp only [output_coeff]
  exact ((D.read_continuous _ _).tendsto _).comp (D.tendsto _ _)

variable {F : ι → MvPowerSeries ι ℂ} {G : Response ι}

/-- Restricting the weighted field equation to one variable gives
the response on that arc. -/
def System.restricts (G : Response ι) : Prop :=
  ∀ A : Surface ι, ∀ N c, IsLocalHom ((diagonal N c).comp A) →
    ∀ i, diagonal N c (D.output A (ratio N) i) = G ((diagonal N c).comp A) i

theorem Endpoint.of_system {n : ℕ} {L : ι → Fin n → AnalyticDirection ι n}
    (hr : Reads F G) (he : D.restricts G)
    (hl : ∀ a : Arc ι, IsLocalHom a → (∀ i, a (F i) = 0) →
      ∀ v : ι × Fin n → Series, (∀ i, constantCoeff (v i) = 0) →
      ∀ A : Surface ι, (∀ p, constantCoeff (A p) = a p) →
      (∀ i, derivative (A (MvPowerSeries.X i)) = speed v i) →
      ∀ i (j : Fin n), coeff (j.val+1) (D.output A terminalRatio i) =
        MvPolynomial.eval₂Hom a.toRingHom v (MvPolynomial.map (inclusion ι) (L i j))) :
    Endpoint F G L := by
  intro a ha hf v hv A hA hd
  have hu (N : ℕ) (c : ℂ) := local_diagonal a ha A hA N c
  have hw (N : ℕ) (c : ℂ) := he A N c (hu N c)
  refine ⟨_,_,hw,D.limit A,?_,hl a ha hf v hv A hA hd⟩
  have hc : Comparison (fun i => A (F i)) (fun N => D.output A (ratio N)) := by
    intro N c
    simp only [hw N c]
    exact hr _ (hu N c)
  have hz (i : ι) : coeff 0 (A (F i)) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply,hA,hf]
  intro i
  apply PowerSeries.ext
  intro k
  rw [← hc.first (D.limit A) (j := 0) (k := k) (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
    (fun r l _ => by rw [hz,map_zero]),hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
