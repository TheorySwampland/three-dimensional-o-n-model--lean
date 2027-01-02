module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Bound
import Mathlib.Tactic.Linarith

/-! Complete the renewal with the chosen signed layers. A single choice supplies both output widths and the same physical period correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : Flow.Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ]
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ δ : ℝ}


open Meet.Weight (actual threshold)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable {J w₀ : ℕ → ℝ} {T : ℕ → F.Tone → ℝ} {C₀ : ℝ}
    {graph : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    (e : Coupling.Observed l w J F u T z₀ graph C₀ D f h Z read σ d v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

local notation "U₀" => lagCut w J (rawColumn w J K)

set_option maxHeartbeats 5100000
set_option maxRecDepth 6144

variable {τ : Arm.Rate} {H₀ : ℝ}

theorem layers (data : B.PeriodData)
    (hαu : α.val < u.val) (hu' : 2*u.val ≤ 1)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w₀ 2) (hn : ∀ n, 0 ≤ w₀ n)
    (hw₀ : w = Radial.Measured.cost d w₀ 1) (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (hedge : Recenter.Follows l w J R v)
    (hbase : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0)
    (htr : Translates l w d v (fun s => v (s+1)))
    (htp : Translates l w d e.raw (fun s => e.raw (s+1)))
    (hp : F.Paid N F.bound) (hfit : Flow.Fit F) (hperiod : 8 < F.period)
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) e.raw q)
    (hK : RefinedField l w J K) (hg : Lag.Growth l w J K)
    (hr : Recenter.CommonValues l w d K)
    (hs : ∀ n M b : ℕ, OnWindow l w F.long n M b (shiftError U₀ v n))
    (hs' : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (P : Family ℕ X Y) (k n M b : ℕ),
      OnWindow l w k n M b (Ordinary.moved (lagCut w J (Ordinary.action R P)) v n))
    (he : ∀ n M : ℕ, ∀ᶠ b in atTop, ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (i : ι),
      |rawColumn w J K 0 s n (fun _ => x) y i -
        Clock.actualArms B u R e.raw (rawColumn w J K) (depth w b) s n x y i| ≤
        A * ‖w s ^ M * ‖x‖ ^ n‖ * ‖y‖)
    (hL : Tendsto (fun n => origin ((U₀) 0 n)) l (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hstage : Arm.Stage l F (Meet.Weight.threshold w J) (actual w J) graph T τ C₀ H₀)
    (hidentity : ∀ (δ : ℝ) (_hδ : Time.Margin F δ)
      (_hα : α.val + δ * Tree.scope F < u.val) (θ : ℝ), θ ∈ Set.Ioo (Time.discount F δ) 1 →
      ∃ Z₁, ∃ h₁ : PeriodLayers B α u (Time.discount F δ) Z₁,
      ∀ η : Flow.Wide, u.val < η.val → η.val < 2*u.val →
      ∃ G : Family ℕ X (X →L[ℝ] X →L[ℝ] Table.Map F.Tone),
        BoundedCoeff l G ∧ ∀ n M b : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) t,
          F.size t ≤ b * window w s →
          |(Layer.load F η.val t)⁻¹ *
              fderiv ℝ (fun z => PowerSeries.coeff (n+1) (graph s (actual w J s) t z)) x y -
            realResponse (h₁.moving θ η) q data.project ((U₀) 0) (Table.eval t) s n x y -
            productTerm G v s x n y t| ≤ C * ‖w s^M * ‖x‖^n‖ * ‖y‖) :
    ∃ y ρ, Nonempty (Chain.Scale.Cap.Physical.Renewal data u (2*u.val) D f h read σ Z l w z₀ y ρ d) := by
  obtain ⟨δ,hδ,hα⟩ := (Time.interval F hαu).exists
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hδ.unit.2
  have ht : θ ∈ Set.Ioo (Time.discount F δ) 1 := ⟨hθ,hθ'⟩
  have hup : 0 < u.val := α.nonneg.trans_lt hαu
  let γ : Flow.Wide := ⟨2*u.val,⟨mul_nonneg two_pos.le hup.le,hu'⟩⟩
  have hγ : u.val < γ.val := by change u.val < 2*u.val; linarith
  obtain ⟨r',hmid,hout⟩ := exists_between hγ
  let η : Flow.Wide := ⟨r',⟨hup.le.trans hmid.le,hout.le.trans γ.le_one⟩⟩
  obtain ⟨Z₁,hp₁,hg₁⟩ := hidentity δ hδ hα θ ht
  obtain ⟨G,hG,h⟩ := hg₁ η hmid hout
  have hV : BoundedCoeff l ((U₀) 0) := by
    intro n
    obtain ⟨A,_,ha⟩ := hK.bound hw hJ 1 one_pos n
    refine IsBigO.of_bound A ?_
    filter_upwards [ha] with s hs
    simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,norm_one] using hs 0
  have hroom := Contact.room hw hJ.nonneg hJ.room
  have hi := hp₁.control (p := e.row) (z := z₀) (γ := γ) (η := η) data ht hmid hout
    hw e.view.bounded hq hV e.bounded hG hstage e.matched hroom h
  obtain ⟨a,ha⟩ := B.rates_analytic u
  obtain ⟨Q,hQ⟩ := period_power_analytic (G := X) F.long
  obtain ⟨m,hB,hB',hm,hupdate⟩ := update (axis := axis) e data hw hJ hl hu hn hw₀ hnext hR h₀
    hedge hbase hz hf hZ htr htp hp hfit hperiod hK hg hr hs hs' he hL ha hQ
  have hd := (m F.long).speed
  have h₁ := (m F.long).flat
  have ho := (e.view.finite.first hz hf hZ 0).1
  rw [hbase] at ho
  obtain ⟨t,hT⟩ := hp₁.moving_analytic data hγ ht
  obtain ⟨ha₀,hP⟩ := rates_and_powers hw hbase hz hf hZ e.bounded e.view ha hQ
  obtain ⟨c,t',hflow,hb,hadj,_,hins⟩ := correction_of_rates data hγ axis hw hd e.bounded e.shift h₁
    e.view.bounded ho ha₀ hP hB hB' hm hL hupdate hq (hp₁.physical_rows data hγ ht.1 ht.2)
    (Evaluates.field hT hq.bounded hq.limit hw.zero) (hi t hT)
  let ρ := fun j => data.project.comp (origin ((U₀) 0 j))
  let y := fun j => z₀ j + origin (c j) (ρ j (d j))
  refine ⟨y,ρ,renewal_from_contact (data := data) (t := t') hw hbase hz hf hZ e.bounded
    e.shift e.base ⟨e.view,e.adjacent,e.next⟩ ha hQ axis hB hB' hm hL hupdate hb hadj ?_ ?_ ?_⟩
  · exact Eventually.of_forall fun _ _ _ => ⟨rfl,rfl⟩
  · rw [hbase]
    exact hflow
  · rw [hbase]
    exact hins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing
end
