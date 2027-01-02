module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Route

/-! Place all measurements and all bounded directions on a common central cut. The minimum depth of the physical sensor may be increased after fixing every price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay.Record (Row signal)
open Relay.Epoch.Physical (Sample)
open Lag.Axis (scale field)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ n₀ D d l k P s t₀ : ℕ} {R ρ : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C b₀ ε G Z D₀ σ β H A₂ τ ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

variable {g : Filter ℕ} {T : ℕ → ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem central_cut (F : Flow.Frame κ) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ n, Lag.Band.Cut F d j 0 n := by
  filter_upwards [Lag.Band.available_range F d, eventually_ge_atTop 1] with j hv hj
  have hl : (j:ℝ)^d ≤ (Lag.Axis.scale F 0 j).val :=
    (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) F.period_gt.le).trans (hv 0 (by omega))
  exact Lag.Band.covered hj (Lag.Band.live_of_scale hj hl)

local notation "Y₀" => field F b (fun s j u => Lag.insertMarked lab U s j u (V s j))

theorem window (hu : Exchange.Inputs g T K γ q U)
    (hgeom : TreeJet.Adjust.Geometry F b m t₀ N B R ρ ε)
    (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ ε)
    (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hG : 0 ≤ G) (hg : G ≤ D₀)
    (hβ : 0 < β) (hB : 1 < B) (hσ : 0 < σ) (hs : σ < 1) (hH : 0 ≤ H)
    (hd : 4*N+8 ≤ d) (hD : TreeJet.Layout.budget m N ≤ D) (hl : 2 ≤ l)
    (hA : Record.request a m σ H ≤ A₂)
    (hV : ∀ r ≥ 2, ∀ δ > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late g T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r) (exp (δ*z.2)) (V z.1 z.2 x y))
    (hy : ∀ᶠ z in late g T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      ∀ n, Lag.Band.Cut F d z.2 0 n → MeasuredLevels n z.2 k F (Y₀ z.1 x y) σ)
    (hw : ∀ᶠ z : ℕ × ℕ in late g T,
      ∃ L, ∃ α : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
      Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g₀ ξ τ₀ hc γ q θ η hu.baseline z α W ∧
      Relative.Resolution ν z.2 N n₀ θ ∧ G * ((z.2:ℝ)^(4*N+8))^(-β) ≤ a.η/2 ∧
      ∀ x : X, ‖x‖ ≤ 1 →
        Epoch.Evidence K a.u D z.2 k σ t.c A₂
          (table (U := U) (hu.baseline z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x) ∧
        ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
          (h : Context K N z.2 B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m),
        (z.2:ℝ)^(4*N+8) ≤ r.val → (Layout.level F.ratio r n).val ≤ (width m:ℝ)^z.2 →
        Live.Chosen (Live.half a) hν h hp α (table (U := U) (hu.baseline z.1 (-(z.2:ℤ)))
          (Layout.domain m z.2) x) lab U z.1 x k P Z G β σ H A₂ τ
          (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1))) (Lmin : ℕ) :
    ∀ᶠ z : ℕ × ℕ in late g T, Nonempty (Scene (U := U) a t hν e F R ρ ε
      ψ g₀ ξ τ₀ hc γ q θ η hu.baseline lab V d N n₀ D P L₀ Lmin Z G β H A₂ τ z) := by
  have htime := scheduled a t m d G Z hσ (hs.trans (by norm_num)) hA
  have hcent := Record.centers hgeom hc hR hρ
  have hret := Epoch.Physical.returns hu hD k hσ (1+a.u.l*H) V hV
  have hm : 1 < (width m:ℝ) := F.period_gt.trans_eq hgeom.width_eq
  have hL := (tendsto_pow_atTop_atTop_of_one_lt hm).eventually_ge_atTop (R.val*width Lmin)
  filter_upwards [hw,hy,hret,TreeJet.late_high.eventually htime,TreeJet.late_high.eventually hcent,
    TreeJet.late_high.eventually (central_cut F d),TreeJet.late_high.eventually hL]
    with z hw₀ hy₀ hv ht hcent₀ hcut hL₀
  obtain ⟨L,α,W,hp,hres,hall,hr⟩ := hw₀
  obtain ⟨n,hn⟩ := hcut
  obtain ⟨hr₀,_,_,hv₀,_⟩ := Record.step_bounds hgeom.width_eq hgeom.ratio hn
  let r := scale F (0+n*F.long) z.2
  have hr' : (z.2:ℝ)^(4*N+8) ≤ r.val :=
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht.timely.1) hd).trans hr₀
  let u : ↥(box m) := ⟨0,mem_box_norm.mpr (by simp)⟩
  have hc₀ := hcent₀ n r hr' hv₀ u
  have hlarge : Lmin ≤ L := by
    have hle : (width Lmin:ℝ) ≤ width L := le_of_mul_le_mul_left (hL₀.trans hp.cover) R.property
    have hle' := Nat.cast_le.mp hle
    unfold width at hle'
    omega
  refine ⟨⟨n,hn,hc₀,L,α,W,hp,ht,hres,hall,hlarge,?_⟩⟩
  intro x hx
  obtain ⟨he,hchosen⟩ := hr x hx
  exact certify (U := U) (V := V) (t := t) (a := a) (x := x) hp ht hres hD hc₀
    (Record.child_bound u) hC hZ hz hG hg hβ hB hσ hH hl hd hall hn hgeom.width_eq he
    (hchosen hc₀ (Record.child_bound u) hr' hv₀) (hu.consistent _ _)
    (hv hp.homogeneous x hx) (fun y by' => hy₀ x hx y by' n hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
