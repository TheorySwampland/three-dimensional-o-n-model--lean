module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Supply

/-! Fix the real transfer budget before enlarging the spatial domain. Every admissible center, radius, and pair of directions uses the same sensor at each observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open PowerSeries (coeff)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

variable {g : Filter ℕ} {T₁ : ℕ → ℕ} {ζ : ℝ}

local notation "tag₀" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

theorem readings_at (hν : IsFreeBoundaryState betaChi ν)
    (hc : Meet.Mixing.Interior K) (hu : Exchange.Inputs g T₁ K γ q U)
    (b : Book κ) [FiniteDimensional ℝ (low Λ b.base w)]
    (e : OrthonormalBasis κ ℝ (low Λ b.base w)) (R : Spacing)
    (hA : 0 ≤ A₀) (hC₀ : 0 ≤ C₀) (hB : 1 < B) (hb : 3 < b₀)
    (k : ℕ) (ρ : Spacing)
    (hselected : Marker.Supply κ hν ψ g₀ ξ τ₀ hc hu tag₀ k ρ)
    (hV : ∀ r ≥ 2, ∀ δ > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late g T₁,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r) (exp (δ*z.2)) (V z.1 z.2 x y))
    (hs : ∀ n₀ L₀ : ℕ, ∀ᶠ z : ℕ × ℕ in late g T₁,
      ∃ L, ∃ α : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
        Lag.Endcap.Domain.Sample (U := U) hν b e R B A₀ C₀ b₀ n₀ L₀ ψ g₀ ξ τ₀ hc γ q
          (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline z (T₁ z.1) α W) :
    ∃ D₁ ≥ (1:ℝ), ∃ a : Fund ν b D₁ A₀ C₀ b₀ B,
    0 < (B:ℝ)^3*a.a.r ∧ (B:ℝ)^3*a.a.r < 1 ∧
    ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ), ∃ β > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
    Z ≤ D₁ ∧ G ≤ D₁ ∧ ∃ N₁ ≥ 2, ∃ n₀ : ℕ,
    ∀ N ≥ N₁, ∀ D ≥ TreeJet.Layout.budget m N, ∀ C ≥ 1, ∀ σ ∈ Set.Ioo (0:ℝ) 1,
    ∀ l : ℕ, ∀ t : Budget a.u k l 2 σ, ∀ M ≥ (0:ℝ), ∀ Lmin : ℕ,
    ∀ᶠ z : ℕ × ℕ in late g T₁, C*z.2 ≤ T₁ z.1 →
      Nonempty (Ready (U := U) a t hν e R ρ ψ g₀ ξ τ₀ hc γ q
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline tag₀ V
        z C (C*z.2) (T₁ z.1) N D n₀ (max L₀ Lmin) Lmin Z G β H
        (Column.request (Live.half a) m σ H (M+1)) M) := by
  obtain ⟨Z,hZ,G,hG,β,hβ,H,hH,L₀,hL₀,hchoose⟩ := hselected
  have hz : Z ≤ max Z G := le_max_left ..
  have hg : G ≤ max Z G := le_max_right ..
  obtain ⟨a⟩ := Clock.fund hν b (hZ.trans hz) hA hC₀ hB hb
  obtain ⟨u,n₀,N₁,_,hfixed⟩ := Epoch.Fixed.threshold hν
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hB)
  refine ⟨_,hZ.trans hz,a,mul_pos (pow_pos hB' _) a.a.pos,a.decay,Z,hZ,G,hG,β,hβ,H,hH,L₀,
    hL₀,hz,hg,max N₁ 2,le_max_right ..,n₀,?_⟩
  intro N hn D hd C hC σ hσ l t M hM Lmin
  obtain ⟨hu₀,hN⟩ := max_le_iff.mp hn
  obtain ⟨huN,hres⟩ := hfixed N hu₀
  let A₂ := Column.request (Live.half a) m σ H (M+1)
  obtain ⟨p,w₀,hpaid⟩ := hchoose b B A₀ C₀ b₀ (max Z G) (Live.half a)
    hz hg N hN D hd n₀ C hC σ hσ.1 A₂
  have hstage := stages hu hc hC hN hd a t hσ.1 A₂ p w₀
  have htime := schedule a t m N G Z H hβ hσ hM
  have hcharge := Column.measured hu hC hd k hσ.1 (1+a.u.l*H) (M+1) V hV
  have hhigh := TreeJet.late_high.comp (higher (l := g) (T := T₁) hC)
  filter_upwards [hs n₀ (max L₀ Lmin),hstage,hcharge,hpaid,hhigh.eventually hres,
    hhigh.eventually htime] with z hs₀ hst hv hp hr ht hT
  obtain ⟨L,P,W,hP⟩ := hs₀
  obtain ⟨hstart,hlarge⟩ := max_le_iff.mp hP.ordinary.large
  have hread := hP.ordinary.fine
  have hj : z.2 ≤ C*z.2 := Nat.le_mul_of_pos_left z.2 hC
  refine prepare (U := U) (V := V) (a := a) (t := t) (lab := tag₀)
    hP ht hr.1 hd rfl hC hT hlarge hC₀ hZ hz (zero_le_one.trans hG) hg hβ hB hσ.1
    (zero_le_one.trans hH) (hu.consistent _ _) hj (hv hP.ordinary.homogeneous)
    (fun x hx => (hst (hu.baseline _ _) x hx).evidence) ?_
  intro x hx n p₀ r F ε h
  have hu' := hst (hu.baseline _ _) x hx
  have hQ := hP.measured (Layout.domain m (C*z.2)) x
  exact hp L hstart hread hr.2 huN (fun i hi => hP.second i (hi.trans hT)) x hx hQ
    hu'.transfer hu'.stable (hu'.stage L (hL₀.trans hstart) P hread.covariant hQ) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
