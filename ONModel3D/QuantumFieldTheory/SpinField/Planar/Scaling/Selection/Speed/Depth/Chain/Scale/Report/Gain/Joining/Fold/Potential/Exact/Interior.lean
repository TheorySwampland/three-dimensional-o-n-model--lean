module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the interior constants before fixing the logarithmic depth of an unquotiented comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Interior (Ready Price Windows defect)
open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian Filter Asymptotics
open Meet (PositiveScale depth)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History Readout offset offset_zero offset_room
  margin margin_pos growing charge_right shield depth_room Trends)

open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Resolved local_representatives)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Inputs Produces Clips Spans Builds)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Allowance)
open Feedback (summed)

def Improves (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L : ℕ) : Prop :=
  ∀ {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {m N : ℕ} {U : Channel (width m) A} {v : Letters A} {E : Detector A X}
    {hN : E.sites ⊆ box N} {hfix : U.push v = v} {hh₀ : Homogeneous v}
    {h₀ : ∀ S z, 0 < entries v S z} {β : Group3 →* Equiv.Perm A}
    {q₀ : ℕ → Letters A} {l : Filter ℕ} {γ₁ ε κ : ℝ},
    Builds I β l q₀ hfix hh₀ h₀ hN γ₁ → 0 < γ₁ →
    ∀ (hc : Meet.Mixing.Interior U) (hκ : 0 < κ), Lower v κ →
    (0:Site) ∉ U.cell → 0 < m → ε ≤ η →
    ∀ k : ℕ, 2 ≤ k → ∀ τ > (0:ℝ), ∃ γ ∈ Set.Ioc (0:ℝ) τ,
    ∀ R₀ : ℕ, ∃ R ≥ R₀, ∃ N₀ : ℕ, ∀ d' > (0:ℝ), ∀ b > (0:ℝ), ∀ d₀ > (0:ℝ),
    ∃ d > (0:ℝ), d ≤ d₀ ∧
    ∀ {σ : Type} {F : Filter σ} [F.NeBot] {K S a' : σ → ℕ} {q : σ → ℕ → Letters A}
      {V : σ → ℕ → ∀ r, Word A r → ℝ} {G : ∀ s, ℕ → Reverse.Row A (S s)} {y : σ → ℝ}
      {P T D₀ : ℝ} {a : ℕ} (hq : ∀ s j, Lower (q s j) κ)
      (_hh : ∀ s j, Homogeneous (q s j)) (hs : ∀ s, N ≤ S s),
      0 < P → 0 < T → 0 < D₀ → 4 ≤ a → PositiveScale F y → K = depth y R →
      (∀ᶠ s in F, exp (K s) ≤ 1+(S s:ℝ)) → Spans l F a' K →
      (∀ s, q s = fun i => q₀ (a' s+(i+1))) →
      (∀ᶠ s in F, Inputs β U (q s) (V s) k N₀ (3*K s+1) d' b D₀ 0 (y s)) →
      (∀ᶠ s in F, ∀ j ≤ 3*K s+1, Decays (q s j) (2*k) d P (V s j)) →
      (∀ᶠ s in F, ∀ j ≤ 2*K s, Reverse.Cost (q s j) k a (y s)⁻¹ (G s j)) →
      (∀ᶠ s in F, ∀ j < 2*K s, Reverse.Cost (q s j) k a (T*y s^((3:ℝ)/2))
        (defect hc hκ (hq s) (G s) (V s) j)) →
      Windows F ν hc q κ ε L K → (∀ᶠ s in F, ‖center E hN (hs s) (G s (K s))‖ ≤ 1) →
    ∃ Z > (0:ℝ), ∀ᶠ s in F, ∀ j : ℕ, 2*j ≤ 3*K s →
      let B := Z*exp (γ*((j:ℤ)-K s).natAbs)*(‖center E hN (hs s) (G s (K s))‖+y s^((3:ℝ)/2))
      Reverse.Cost (q s j) (2*k) (a+1) B (G s j) ∧
      (Physical.Centered (summed (q s j) (V s j)) →
        Source.Bound (q s j) k d (B+B) (summed (q s j) (V s j)))

theorem result {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    Improves ν (cutoff hν) (level hν) := by
  have h := (Actual.Interior.prepare.{0} hν).choose_spec.2.choose_spec
  have hb := (Actual.Sensor.bounds hν).choose_spec.2.choose_spec
  have hp := (Actual.Interior.price hν).choose_spec.2.choose_spec
  intro A I _ _ _ _ _ X _ _ _ m N U v E hN hfix hh₀ h₀ β q₀ l γ₁ ε κ build hγ₁ hc hκ hv
    ho hm hε k hk τ hτ
  obtain ⟨W,_,test⟩ := h k hk
  obtain ⟨ω,hω,hb⟩ := hb k hk
  obtain ⟨ω₂,hω₂,γ₀,hγ₀,hp⟩ := hp k hk
  obtain ⟨r,hr,ρ₀,hρ₀,build⟩ := build k hk
  have hc' := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  let γ := min (min τ γ₁) (min γ₀ (min ω (-log r)/2))
  have hγ : 0 < γ := lt_min (lt_min hτ hγ₁) (lt_min hγ₀ (half_pos (lt_min hω hc')))
  have hγ' : γ < min ω (-log r) := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (lt_min hω hc'))
  refine ⟨γ,⟨hγ,(min_le_left _ _).trans (min_le_left _ _)⟩,fun R₀ => ?_⟩
  obtain ⟨W₂,hW₂⟩ := exists_nat_ge (8/(2*ω₂))
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (8/(γ/2))
  let R := R₀+R₁+2*(W+1)+2*(W₂+1)
  have hR : 8 ≤ γ/2*R := by
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos hγ)).mp (hR₁.trans (Nat.cast_le.mpr (by unfold R; omega)))
  have hW : 8 ≤ 2*ω₂*W₂ := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hW₂
  have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  obtain ⟨N₀,hclip⟩ := Spin.Sweep.clipping R hw hρ₀
  refine ⟨R,by unfold R; omega,N₀,fun d' hd' b hb' d₀ hd₀ => ?_⟩
  obtain ⟨d,hd,hdd,D,hD,S₀,hS₀,C₀,_,prod⟩ := build N₀ d' hd' b hb' d₀ hd₀
  obtain ⟨C,hC,bounds⟩ := hb m d hd
  refine ⟨d,hd,hdd,?_⟩
  obtain ⟨a₀,hal⟩ := Spin.Sweep.allowance I R m 0 hD hr hγ.le
  intro σ F _ K S a' q V G y P T D₀ a hq hh hs hP hT hD₀ ha hy hK he hspan heq
    hz hV hG hdef hw hx
  subst K
  exact unshifted hh test bounds hc hκ hq hv hs ho hm hε hk hd hD hC hP hT hr le_rfl hγ hγ'
    hy rfl hR (by unfold R; omega) he prod ((min_le_left _ _).trans (min_le_right _ _))
    hal ((hclip hy D₀ hD₀ S₀ hS₀.le).mono fun _ h i _ => h i)
    hspan heq hz hV hG hdef hw hx hp hω₂ ha
    ((min_le_right _ _).trans (min_le_left _ _)) hW (by unfold R; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
