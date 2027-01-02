module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Assessment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Ready

/-! For a fixed sufficiently large outer trial the entire family of inner restarts eventually obeys every requested subset estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Pixels)
open Experiment.Reading (regroup)
open Frontier.Letter
open Frontier.Letter.Physical
open Physical.Stationary (Interior mean)
open Physical.Stationary.Measured (Shallow Compared request slack allowance names_bound)
open Physical.TreeLaw (charts areas samples privateRows chartPrice Rules)
open Physical.Ancestor (names)
open Shield.Zoom (Cluster)
open Real (exp log)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {P : Reference.Sensor (Field 2) B}
    {T : Translation.Tilt (Word B m)} {τ δ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (s N : ℕ) (K : Rules B m)
    {r l d₀ extra : ℕ} {κ χ B₀ r₀ y C γ ε z : ℝ}

local notation "L₀" => charts T s N
local notation "Λ" => areas p s id T
local notation "w" => samples p σ h ht s N id
local notation "v₀" => privateRows p σ h ht s N id ρ.kernel K
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Chart Wide)
open Depth.Radial.Magnetic.Word.Restore.Product.Chart (spacing label sizeAt)
open Physical.Stationary.Measured (slack_pos)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Experiment.Reading (groupedReader)

variable {Δ P₁ θ t H : ℝ} {W : Reader (Word B m)} {I : Type} [Fintype I]
    {u : I → Spot} {d : I → ℕ} {n i₀ : ℕ}


set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
theorem obtain_price (hν : IsFreeBoundaryState betaChi ν)
    (b₀ : Balance.Track B ρ J b G) (hp : T.base = (regroup P m).draw (normalizedLaw Q))
    (h₀ : ∀ x, Tendsto (fun i => (w i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T.base (L₀).leaf x)))
    (hup : Shallow L₀ (normalizedLaw Q) P ρ.kernel K (chartPrice h ht s N) r κ χ B₀ r₀ y d₀ extra)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ u v, κ ≤ (ρ.kernel u).mass v)
    (hr : Initial.Margin d₀ (C+extra+1) B₀ (allowance θ) y r₀) (hc : exp r₀ ≤ 3/2)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hθ : 0 < θ) (hP : 0 < P₁)
    (hq : Radial.System Q Δ)
    (hallow : Pick.Allowed (normalizedLaw Q) t (request P₁ χ) ε)
    (hθ' : 3*θ ≤ exp (-(t^ε))) (ht' : 100 ≤ t) (hw : Wide u)
    (hW : Meet.Restart.Tight W)
    (he : ∀ z ∈ box r, ∀ ω, (regroup P m).read ω z = W.sensor.read ω z)
    (c : Chart m n H t u d)
    {A : Finset (L₀).Index}
    (a : Layout A (Depth.Radial.Magnetic.Word.Restore.Product.Chart.spacing m n i₀)
      (Depth.Radial.Magnetic.Word.Restore.Product.Chart.label u d)
      (Depth.Radial.Magnetic.Word.Restore.Product.Chart.sizeAt u d ht')
      (c.level i₀) c.u c.z) (ha : c.Ready ht' i₀ r C a) :
    ∀ᶠ i in atTop, Priced c ((v₀ i).restart b₀ (chartPrice h ht s N) i hν).weight.law
      (fun z x => observed ((Window.region L₀ (Λ i)).grow (i+1)) b i (c.level i₀) c.u c.z z x.2) P₁ θ := by
  have hl (z : Position d) :
      ∀ᶠ i in atTop, Meter (L := L₀) ((v₀ i).restart b₀ (chartPrice h ht s N) i hν).weight.law
        (fun x => extract (L := Window.region L₀ (Λ i)) b
          (((Window.region L₀ (Λ i)).embedding i).project b x.2))
        P (normalizedLaw Q) ρ.kernel (a.only z) (allowance θ) χ 1 θ := by
    obtain ⟨l,hl,hg,hv⟩ := ha.only z
    exact assessment p σ h ht s N K hν b₀ hp h₀ hup hκ hu hk hr hc (a.only z)
      (fun x hx => ha.nodes x (a.only_le z hx))
      (fun _ hx _ hy hxy => ha.apart (a.only_le z hx) (a.only_le z hy) hxy)
      (a.inside ha.inside z) hl hg zero_le_one
      (names_bound le_rfl (hv.trans_eq (mul_one C).symm) extra) hθ
  unfold Priced
  refine eventually_all.mpr fun S => ?_
  by_cases hS : S.Nonempty
  · have hv := rate_large u ht' hS
    have hf := assessment p σ h ht s N K hν b₀ hp h₀ hup hκ hu hk hr hc A ha.nodes
      ha.apart ha.inside (c.apex_pos i₀) ha.grouped (zero_le_one.trans hv)
      (names_bound hv ha.cost extra)
      (slack_pos P₁ (by linarith only [ht'] : 0 < t) (Fintype.card (Position d)))
    filter_upwards [hf,eventually_all.mpr hl] with i hi hi' f h₁ h₂
    exact Layout.combined (I := I) (d := d) (p := u) (L := L₀) (A := A)
      (s := Depth.Radial.Magnetic.Word.Restore.Product.Chart.spacing m n i₀)
      (δ := Depth.Radial.Magnetic.Word.Restore.Product.Chart.sizeAt u d ht')
      (k := c.level i₀) (u₁ := c.u) (v := c.z) (n := r)
      (P := P) (H := ρ.kernel) (W₀ := W)
      (t := t) (χ := χ) (P₁ := P₁) (θ := θ) (ε := ε) (V := rate u d t)
      (ν₀ := ((v₀ i).restart b₀ (chartPrice h ht s N) i hν).weight.law)
      (X := fun x => extract (L := Window.region L₀ (Λ i)) b
        (((Window.region L₀ (Λ i)).embedding i).project b x.2))
      (Y := fun z x => observed ((Window.region L₀ (Λ i)).grow (i+1))
        b i (c.level i₀) c.u c.z z x.2) a hq hallow ht' hw (fun _ => rfl) ha.inside (fun _ _ => rfl) hW he
      hχ hχ' hθ hP hθ' (zero_le_one.trans hv)
      (fun x => a.observe ((Window.region L₀ (Λ i)).embedding i) b x.2) hi hi' S hS f
      (fun z => a.sample_measurable b₀ Experiment.Layout.forest_separate P z (f z)) h₁ h₂
  rw [not_nonempty_iff_eq_empty.mp hS]
  filter_upwards with i f _ _
  exact empty_product c ht'
    (fun z x => observed ((Window.region L₀ (Λ i)).grow (i+1))
      b i (c.level i₀) c.u c.z z x.2) f P₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
