module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Path

/-! Every sparse path on the actual displacement window admits a Taylor comparison at arbitrary accuracy. The order is fixed before taking the moving limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
open Filter Real Meet
open Chain.Scale.Report (gap)
open scoped Topology
variable {l : Filter ℕ} {a : ℕ → ℝ} {D : ℕ} {v z : ℕ → ℤ → Letters A}
    {Z : Detector A X}
variable {T₀ : ℕ → ℕ}
local notation "J₀" => depth a D
local notation "y₀" => fun s => gap Z v z s 0

variable [Nonempty A] [MeasurableSingletonClass A]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 3500 in
theorem comparison (ha : PositiveScale l a) (hD : 1 ≤ D)
    (hy : ∀ᶠ s in l, ‖gap Z v z s 0‖ ≤ a s)
    (hp : ∀ s i S y, 0 < entries (v s i) S y) (hq : ∀ s i S y, 0 < entries (z s i) S y)
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i) (hc : Consistent U)
    (ht : Track.Long l J₀ T₀) (hf : Survey.Forward l (Probe.scale J₀) T₀ K U)
    (hr : Toll.Updates l J₀ K v) (hd : Track.Controlled K l J₀ z U)
    (hm : Track.Screened K l J₀ v) (hn : Track.Screened K l J₀ z)
    (hprice : Trace.Cost l J₀ K U)
    (hv : Actual.Drift.Variation l a Z v z U) :
    Trace.Comparison l a J₀ K v U y₀ := by
  intro B r hB
  let N := order r
  filter_upwards [eventually_ge_atTop N,initial ha hc hv D B (2*(r+3))] with k hk h₀
  have he := ha.zero.const_mul (k+1:ℝ)
  rw [mul_zero] at he
  have hd' := (eventually_all_finset (range (k+1))).mpr fun t _ =>
    hd t 1 N B hB le_rfl
  filter_upwards [ha.pos,ha.zero.eventually_le_const (by norm_num : (0:ℝ)<1/50),
    he.eventually_le_const (by norm_num : (0:ℝ)<1/4),hy,cheap ha hD N,length ha hD B,
    h₀,hd',hm N B hB,hn N B hB,hr B,advances ht hf B k N,prices ha hB hprice k N]
    with s hpos hsmall hlarge hys hcheap hlen hb hh h₁ h₂ hr' hf' h₃ n hnj i S I _ F h
  let w := gap Z v z s 0
  let x := (a s)⁻¹ • w
  have hw : a s • x = w := smul_inv_smul₀ hpos.ne' w
  have hx : ‖x‖ ≤ 1 := unit hpos hys
  have hy' : ‖a s • x‖ ≤ 1 := by rw [hw]; exact hys.trans (by linarith)
  have budget' := budget r hk hpos hsmall hlarge hcheap
  have hi : Input K (v s) (z s) U s (J₀ s) k N N B x (a s) (a s)⁻¹ (a s^(2*(r+3))) := by
    refine ⟨fun t ht i _ _ _ F hp => h₃ t ht i F hp x hx,?_,hr',
      fun i hi => hf' i hi _ hy',h₁,h₂,fun d hd => hh d (mem_range_succ_iff.mpr hd)⟩
    rw [hw]
    exact hb
  have hpath := path (hp s) (hq s) (hu s) hc hy' budget' hi h hnj
  rw [hw,pow_succ',← mul_assoc] at hpath
  exact hpath.trans (mul_le_of_le_one_left (pow_pos hpos _).le (hlen n hnj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
