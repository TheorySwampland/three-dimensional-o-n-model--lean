module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Read

/-! Compare every ready factor of the program with the measured extension. Only registered products of at most two templates pay for terminal substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution

open Critical Reference Network Finset WordJet PowerSeries
open Flow.Mark (Book Leg)
open Contact (Words probe marks)
open Magnetic.Word.Geometry (Ready scene)
open Lag (replace)
open Rebase (probeAt direct price)
open Survey (Index)
open Real (exp)
open scoped Classical

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {s j s' l k : ℕ} {ε : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {T : FormalMultilinearSeries ℝ X X} {x : X}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Baseline table StableLaw)
open Relay.Layout (Readout domain)
open Absolute (list labels)

variable [Fintype κ] {A : Type} [Fintype A]
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {m N B n P D : ℕ} {K : Channel (width m) A}
    {R ρ r : Spacing} {E H Z A₂ C σ δ : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ}

variable [Nonempty A] {hb : Baseline U s (-(j:ℤ))}

set_option maxHeartbeats 1700000 in
theorem word (hc : Controls m k (Endpoint.length F + Endpoint.length F) lab U p s' l b t ε E Z)
    (ht : Common U s j s' l k T) (hEZ : 0 ≤ E+Z)
    (hm : Terminal.Measured h (table hb (domain m j) x) f lab U s x k H A₂)
    (hv : ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j) (hj : j ≤ 2*l) (hx : ‖x‖ ≤ 1)
    (hl : Endpoint.length F + Endpoint.length F ≤ j) (hd : TreeJet.Layout.budget m N ≤ D)
    (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hp : Bundle.Permits (Endpoint.length F + Endpoint.length F) j H C A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) δ (exp (-A₂*j)) (table hb (domain m j) x))
    (hr : ∀ y z, List.Perm y z → p s' l y = p s' l z) (hu : Ready ε t l u) :
    testNorm k 1 (probeAt b p s' l t T x u - Dynamic.physical b
      (Ladder.reader h (table hb (domain m j) x) f (Signal.step F l) (remaining p s' l t T x)) t u)
      ≤ price T k * (E+Z) + exp (-C*j) := by
  let Y := Location.known F b (Signal.step F l) r n
  let V := Location.assign F b (Signal.step F l) r n (Endpoint.measured h f)
  let L := Endpoint.length F + Endpoint.length F
  change testNorm k 1 (probeAt b p s' l t T x u -
    Cut.Free.functional (Moment.choose Y V L (table hb (domain m j) x) (remaining p s' l t T x))
      (u.map (Cut.Free.token Direction ∘ labels b t)).prod) ≤ _
  rw [Cut.Free.functional_product,Moment.choose]
  by_cases h₀ : Moment.Known Y L (u.map (labels b t))
  · rw [ite_eq_left h₀]
    have hcard : u.card ≤ L := by simpa only [Multiset.card_map] using h₀.1
    obtain ⟨a,ha⟩ := Absolute.realize h₀
    have h₁ := hc.bound ht hEZ h hu hcard hx hv hj ha
    have h₂ := Terminal.direct hm ha hu hcard hl hd hH hσ hσ' hδ hδ' hp hs
    rw [← neg_sub,map_neg_eq_map] at h₂
    exact (WordJet.Refine.triangle ..).trans (add_le_add h₁ h₂)
  rw [ite_eq_right h₀,untouched hr hu,sub_self,map_zero]
  exact add_nonneg (mul_nonneg (Rebase.positive ..) hEZ) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end
