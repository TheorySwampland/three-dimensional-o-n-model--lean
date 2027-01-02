module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Fee

/-! Fold one actual timed arm. The estimate uses the pairing and bridge
errors before inversion. Neither endpoint is assumed invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (u : Wide)
open WordJet PowerSeries
open Meet.Graph (Entries)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Flow.Grade.Fixed (fold spread)

variable {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (q : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p))

theorem single
    (hP : B.fold = Frame.array (fold s e q)) (hS : B.spread = Frame.array (spread s e q))
    (hp : F.Paid N F.bound) (l : ℕ) (θ : X → ℤ → Table.Map F.Tone) (x : X)
    (hθ : ∀ t, AnalyticAt ℝ (fun z => θ z t) 0)
    (hG : IsUnit (rawGram F (byPeriod o u l (θ 0))))
    {K U V' : ℝ} {k i : ℕ} (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hd : Entries realNorm ((inverse B u l θ x).map (coeff 0)) K)
    (hm : ∀ j, j = 0 ∨ j = l+1 →
      let A := scaled F (words o u l θ x) j
      Entries (testNorm k 1) A U ∧ ∀ a, Entries (testNorm k 1) (conjugate (rotation s e a) A - A) V')
    (hi : i ≤ k) (a : ι) (c : κ) :
    |(∑ d, jetValue (Lag.Clock.arm B u l a d ∘ θ) i x * B.fold (d,c)) -
      ∑ j, B.fold (a,j) * jetValue (timed B u l j c ∘ θ) i x| ≤
        price B.fold * (changePrice κ k K U * V') := by
  obtain ⟨_,hD,hA⟩ := system B u hp θ l hθ hG x
  let A := scaled F (words o u l θ x) (l+1)
  let D := inverse B u l θ x
  let M := (A * D).map (coeff i)
  have he (j r) : M j r = jetValue (timed B u l j r ∘ θ) i x := by
    unfold M A D
    rw [Matrix.map_apply,scaled,Matrix.smul_mul,Matrix.smul_apply,← hA,coeff_jet]
  have h₀ := hm 0 (Or.inl rfl)
  simp only [scaled,pow_zero,one_smul] at h₀
  have h₁ := hm (l+1) (Or.inr rfl)
  have h (g) := read_error hi (product_error (rotation_orthogonal s e g)
    (rotation_bound s e g) hK hU hD hd h₁.1 h₀.1 (h₁.2 g) (h₀.2 g))
  have hr := right s e q hP hS (M := M) h a c
  simp only [he] at hr
  simp only [arm B u θ l (timed_analytic B u hp θ l hθ hG)]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
